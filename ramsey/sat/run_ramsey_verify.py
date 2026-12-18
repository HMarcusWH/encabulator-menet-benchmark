"""Check Theorems 1.3, 1.4, 1.5 of arXiv:2611.26896 on small cases by SAT."""
import sys, json, time, itertools, random
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import *

OUT = f'{ROOT}/ramsey/results/ramsey_verify.json'
res = {'thm13': [], 'thm14': [], 'thm15': []}
bad = []


def burr_roberts(orders):
    t = sum(1 for a in orders if a % 2)
    return sum(a - 2 for a in orders) + (1 if (t % 2 == 0 and t > 0) else 2)


def thm15(stars, nests):
    t1 = sum(1 for a in stars if a % 2)
    t2 = sum(1 for b in nests if b % 4 == 0)
    assert t2 <= 1
    base = sum(a - 2 for a in stars) + sum(b - 2 for b in nests)
    if t1 == 0:
        return base + 2
    if t1 % 2 == 0:
        return base + 1
    return base + (2 if t2 == 0 else 1)


def cat_classes(a, group):
    seen, out = set(), []
    for w, (aa, E) in separated_caterpillars(a).items():
        key = frozenset(patterns(E, a, group))
        if key not in seen:
            seen.add(key)
            out.append((w, (aa, E, 'cat')))
    return out


t0 = time.time()
maxa = int(sys.argv[1]) if len(sys.argv) > 1 else 6
# ---------------- Theorem 1.3, k = 2: every pair of separated caterpillars
for group in ('cyc', 'dih'):
    cl = {a: cat_classes(a, group) for a in range(2, maxa + 1)}
    for a in range(2, maxa + 1):
        for b in range(a, maxa + 1):
            for (w1, H1), (w2, H2) in itertools.product(cl[a], cl[b]):
                if a == b and w1 > w2:
                    continue
                pred = burr_roberts([a, b])
                got, ok = ramsey([H1, H2], group, start=pred)
                res['thm13'].append(dict(group=group, H=[w1, w2], orders=[a, b], R=got, pred=pred, witness_ok=ok))
                if got != pred or not ok:
                    bad.append(('thm13', group, w1, w2, got, pred, ok))
    print(f'Thm 1.3 k=2 {group}: done ({len(res["thm13"])} cases) {time.time()-t0:.1f}s, bad={len(bad)}', flush=True)

# ---------------- Theorem 1.3, k = 3 on orders <= 5 (all caterpillar classes, cyclic), sampled
random.seed(1)
for group in ('cyc', 'dih'):
    cl = {a: cat_classes(a, group) for a in range(2, 6)}
    combos = list(itertools.combinations_with_replacement(range(2, 6), 3))
    for orders in combos:
        choices = [cl[a] for a in orders]
        allc = list(itertools.product(*choices))
        for pick in random.sample(allc, min(6, len(allc))):
            Hs = [h for _, h in pick]
            pred = burr_roberts(list(orders))
            got, ok = ramsey(Hs, group, start=pred)
            res['thm13'].append(dict(group=group, H=[w for w, _ in pick], orders=list(orders), R=got, pred=pred, witness_ok=ok))
            if got != pred or not ok:
                bad.append(('thm13k3', group, [w for w, _ in pick], got, pred, ok))
    print(f'Thm 1.3 k=3 {group}: done {time.time()-t0:.1f}s, bad={len(bad)}', flush=True)

# ---------------- Theorem 1.4: F contains the monotone cycle C_a, H a separated caterpillar of order b
random.seed(2)
for group in ('cyc', 'dih'):
    for a in range(2, 6):
        aa, Cmon = monotone_cycle(a)
        extra = [e for e in itertools.combinations(range(a), 2) if tuple(sorted(e)) not in set(map(tuple, map(sorted, Cmon)))]
        Fs = [('Cmon', Cmon), ('K', list(itertools.combinations(range(a), 2)))]
        if extra:
            sub = random.sample(extra, max(1, len(extra) // 2))
            Fs.append(('Cmon+half', Cmon + sub))
        for b in range(1, 6):
            if (a - 1) * (b - 1) + 1 > 14:
                continue
            for fname, FE in Fs:
                for w, H in (cat_classes(b, group) if b >= 2 else [('', (1, [], 'cat'))]):
                    pred = 1 + (a - 1) * (b - 1)
                    got, ok = ramsey([(a, FE, 'F'), H], group, start=max(pred, 1))
                    res['thm14'].append(dict(group=group, a=a, F=fname, b=b, H=w, R=got, pred=pred, witness_ok=ok))
                    if got != pred or not ok:
                        bad.append(('thm14', group, a, fname, b, w, got, pred, ok))
    print(f'Thm 1.4 {group}: done {time.time()-t0:.1f}s, bad={len(bad)}', flush=True)

# ---------------- Theorem 1.5: stars and nested matchings, at most one nested order divisible by 4
cases = []
for r in range(0, 3):
    for l in range(0, 3):
        if r + l == 0 or r + l > 3:
            continue
        for stars in itertools.combinations_with_replacement(range(2, 7), r):
            for nests in itertools.combinations_with_replacement((2, 4, 6, 8, 10), l):
                if sum(1 for b in nests if b % 4 == 0) > 1:
                    continue
                pred = thm15(stars, nests)
                if pred > 13:
                    continue
                cases.append((stars, nests, pred))
for stars, nests, pred in cases:
    Hs = [(*star(a), 'star') for a in stars] + [(*nested_matching(b), 'nest') for b in nests]
    got, ok = ramsey(Hs, 'cyc', start=pred)
    res['thm15'].append(dict(stars=list(stars), nests=list(nests), R=got, pred=pred, witness_ok=ok))
    if got != pred or not ok:
        bad.append(('thm15', stars, nests, got, pred, ok))
print(f'Thm 1.5: {len(cases)} cases done {time.time()-t0:.1f}s, bad={len(bad)}', flush=True)

res['bad'] = bad
json.dump(res, open(OUT, 'w'), indent=0, default=str)
print('TOTAL cases:', sum(len(v) for k, v in res.items() if k != 'bad'), 'BAD:', len(bad))
for b in bad[:30]:
    print(b)
