"""Explore Problems 5.1-5.3 of arXiv:2611.26896 on small cases by SAT."""
import sys, json, time, itertools
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import *

part = sys.argv[1]
TO = float(sys.argv[2]) if len(sys.argv) > 2 else 600
OUT = f'{ROOT}/ramsey/results/ramsey_explore_{part}.json'
rows = []
t0 = time.time()

M = lambda b: (*nested_matching(b), 'nest')
St = lambda a: (*star(a), 'star')


def decide(graphs, base, group='cyc'):
    """Find R exactly: R = least n with no avoiding colouring. Starts near base+1 and walks
    in both directions; exact iff status[R] == UNSAT and status[R-1] is a verified colouring."""
    status = {}
    def st(n):
        if n not in status:
            s_, col = solve_tl(n, graphs, group, TO)
            if s_ == 'SAT':
                s_ = 'SAT-verified' if check_colouring(n, col, graphs, group) else 'SAT-CHECK-FAILED'
            status[n] = s_
        return status[n]
    n = base + 1
    # walk down while n-1 is UNSAT
    while n - 1 >= 1 and st(n - 1) == 'UNSAT':
        n -= 1
    # walk up while n is SAT
    while st(n) == 'SAT-verified':
        n += 1
    R = n if st(n) == 'UNSAT' else None
    exact = R is not None and (R - 1 < 1 or status.get(R - 1) == 'SAT-verified')
    return R, exact, status


if part == 'p51':
    # several nested matchings with at least two orders divisible by four
    cases = []
    for l in (2, 3, 4, 5):
        for bs in itertools.combinations_with_replacement((4, 6, 8, 10, 12), l):
            t2 = sum(1 for b in bs if b % 4 == 0)
            base = sum(b - 2 for b in bs)
            if t2 >= 2 and base + 2 <= 15 and not (l >= 4 and base + 2 > 13):
                cases.append(bs)
    for bs in cases:
        base = sum(b - 2 for b in bs)
        R, exact, status = decide([M(b) for b in bs], base)
        t2 = sum(1 for b in bs if b % 4 == 0)
        rows.append(dict(nests=list(bs), t2=t2, base=base, R=R, exact=exact, status=status))
        print(bs, 't2=', t2, 'base=', base, 'R=', R, 'exact' if exact else 'OPEN', status, f'{time.time()-t0:.0f}s', flush=True)

elif part == 'p52':
    # stars and nested matchings with at least two nested orders divisible by four
    cases = []
    for r in (1, 2):
        for stars in itertools.combinations_with_replacement(range(2, 7), r):
            for l in (2, 3):
                for bs in itertools.combinations_with_replacement((4, 6, 8), l):
                    t2 = sum(1 for b in bs if b % 4 == 0)
                    base = sum(a - 2 for a in stars) + sum(b - 2 for b in bs)
                    if t2 >= 2 and base + 2 <= 14:
                        cases.append((stars, bs))
    for stars, bs in cases:
        base = sum(a - 2 for a in stars) + sum(b - 2 for b in bs)
        R, exact, status = decide([St(a) for a in stars] + [M(b) for b in bs], base)
        t1 = sum(1 for a in stars if a % 2)
        t2 = sum(1 for b in bs if b % 4 == 0)
        rows.append(dict(stars=list(stars), nests=list(bs), t1=t1, t2=t2, base=base, R=R, exact=exact, status=status))
        print(stars, bs, 't1=', t1, 't2=', t2, 'base=', base, 'R=', R, 'exact' if exact else 'OPEN', status, f'{time.time()-t0:.0f}s', flush=True)

elif part == 'p53':
    # separated caterpillars (every rotation class) versus nested matchings, cyclic and dihedral
    def thm15_pred(stars, nests):
        t1 = sum(1 for a in stars if a % 2)
        t2 = sum(1 for b in nests if b % 4 == 0)
        base = sum(a - 2 for a in stars) + sum(b - 2 for b in nests)
        if t2 >= 2:
            return None
        if t1 == 0:
            return base + 2
        if t1 % 2 == 0:
            return base + 1
        return base + (2 if t2 == 0 else 1)
    for group in ('cyc', 'dih'):
        for a in range(2, 8):
            seen = set()
            cls = []
            for w, (aa, E) in separated_caterpillars(a).items():
                key = frozenset(patterns(E, a, group))
                if key not in seen:
                    seen.add(key)
                    cls.append((w, (aa, E, 'cat')))
            for b in (2, 4, 6, 8):
                pred = thm15_pred([a], [b])
                if pred > 13:
                    continue
                for w, H in cls:
                    base = a - 2 + b - 2
                    R, exact, status = decide([H, M(b)], base, group)
                    rows.append(dict(group=group, a=a, cat=w, b=b, R=R, exact=exact, star_formula=pred, status=status))
                    flag = '' if R == pred else '  <-- DIFFERS FROM STAR FORMULA'
                    print(group, 'a=', a, 'cat=', w or '-', 'b=', b, 'R=', R, 'star-formula=', pred,
                          'exact' if exact else 'OPEN', flag, f'{time.time()-t0:.0f}s', flush=True)

json.dump(rows, open(OUT, 'w'), indent=0)
print('done', len(rows), f'{time.time()-t0:.0f}s')
