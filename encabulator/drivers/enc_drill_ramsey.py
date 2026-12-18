"""Arithmetic cores of the Ramsey upper bounds, certified by the Encabulator as LP infeasibility.

Counting LP for colours j = 1..k on N vertices (equality form, all variables >= 0):
    x_j + s_j = cap_j            cap_j = floor((a_j - 2) N / 2) for a caterpillar/star colour (Thm 2.7)
                                 cap_j = N (b_j/2 - 1)          for a nested-matching colour (Lemma 4.1, N layers)
    sum_j x_j = C(N, 2)
Infeasible  <=>  sum_j cap_j < C(N, 2), which is the counting step of the upper bound R <= N.
Layer LP (Proposition, step (i)), a odd, b = 0 mod 4, n = a + b - 3, q = (b - 2)/2:
    g + s_g = (a-2) n / 2,  y0 + s0 = q - 1,  Y + sY = (n-1) q,  g + y0 + Y = C(n, 2)   is infeasible
    (and likewise with g capped at (a-2)n/2 - 1): every layer holds exactly q blue edges and G is extremal.
Each LP goes build_goal -> plan_proof(linear-program) -> verify_proof -> lean_export.
The graph-theoretic inputs (Thm 2.7, Lemma 4.1) are hypotheses here, not part of the certificate.
"""
import sys, json, os, time
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc

OUT = f'{ROOT}/encabulator/results/ramsey/lp'
E = Enc(); CALLS = {}


def call(name, args):
    CALLS[name] = CALLS.get(name, 0) + 1
    r = E.call(name, args)
    if r['isError']:
        raise RuntimeError(f'{name}: {json.dumps(r)[:400]}')
    return r['result']


def certify(tag, A, b, meaning):
    n = len(A[0]); m = len(A)
    S = lambda v: [str(x) for x in v]
    prob = {'objective': S([0] * n), 'constraints': [S(r) for r in A], 'rhs': S(b)}
    typed = {'objective': {'type': 'vector', 'length': n, 'entries': S([0] * n)},
             'constraints': {'type': 'matrix', 'rows': m, 'columns': n, 'entries': [S(r) for r in A]},
             'rhs': {'type': 'vector', 'length': m, 'entries': S(b)}}
    goal = call('build_goal', {'expression': {'predicate': 'linearProgramInfeasible', 'arguments': {'problem': typed}}})['goal']
    plan = call('plan_proof', {'family': 'linear-program', 'problem': prob, 'goal': goal})
    rec = {'tag': tag, 'meaning': meaning, 'A': A, 'b': b, 'goal': goal, 'plan': plan}
    if plan.get('status') == 'established':
        rec['verify'] = call('verify_proof', {'proof': plan['proof'], 'goal': goal})
        rec['export'] = call('lean_export', {'proof': plan['proof'], 'goal': goal})
        # independent re-check of the Farkas multiplier: y^T A >= 0 and y^T b < 0
        y = [__import__('fractions').Fraction(x) for x in plan['proof']['steps'][-1]['witness']['dual']] \
            if 'dual' in plan['proof']['steps'][-1].get('witness', {}) else None
        if y is None:
            for st in plan['proof']['steps']:
                w = st.get('witness') or {}
                if isinstance(w, dict) and 'dual' in w:
                    y = [__import__('fractions').Fraction(x) for x in w['dual']]
        rec['recheck'] = y is not None and all(sum(y[i] * A[i][j] for i in range(m)) >= 0 for j in range(n)) \
            and sum(y[i] * b[i] for i in range(m)) < 0
    rec['established'] = plan.get('status') == 'established' and rec.get('verify', {}).get('status') == 'established'
    json.dump(rec, open(f'{OUT}/{tag}.json', 'w'))
    return rec


def counting(colours, N):
    """colours: list of ('S', a) or ('M', b). Returns (A, b, caps)."""
    k = len(colours)
    caps = [((a - 2) * N) // 2 if t == 'S' else N * (a // 2 - 1) for t, a in colours]
    A = []
    for j in range(k):
        r = [0] * (2 * k); r[j] = 1; r[k + j] = 1; A.append(r)
    A.append([1] * k + [0] * k)
    return A, caps + [N * (N - 1) // 2], caps


def star_nested_value(as_, bs):
    t1 = sum(a % 2 for a in as_); t2 = sum(1 for b in bs if b % 4 == 0)
    base = sum(a - 2 for a in as_) + sum(b - 2 for b in bs)
    if t1 == 0:
        return base + 2
    if t1 % 2 == 0:
        return base + 1
    return base + (2 if t2 == 0 else 1)


results = []
t0 = time.time()
# (1) Theorem 1.5 (one star, one nested matching): counting bound at N = R, a in 2..9, b in 2..16 even
for a in range(2, 10):
    for b in range(2, 17, 2):
        R = star_nested_value([a], [b])
        A, rhs, caps = counting([('S', a), ('M', b)], R)
        parity_case = (a % 2 == 1 and b % 4 == 0)
        if sum(caps) >= R * (R - 1) // 2:
            results.append({'tag': f'thm15_S{a}_M{b}', 'N': R, 'caps': caps, 'counting_suffices': False,
                            'parity_case': parity_case}); continue
        rec = certify(f'thm15_S{a}_M{b}_N{R}', A, rhs,
                      f'counting step of R(S_{a}, M_{b}) <= {R}: caps {caps} sum < C({R},2) = {R*(R-1)//2}')
        results.append({'tag': rec['tag'], 'N': R, 'caps': caps, 'counting_suffices': True, 'parity_case': parity_case,
                        'established': rec['established'], 'recheck': rec.get('recheck')})
# (2) Problem 5.3 "+1" bound for every separated caterpillar: N = a + b - 2, a odd, b = 0 mod 4
for a, b in [(3, 4), (3, 8), (3, 12), (5, 4), (5, 8), (5, 12), (5, 16), (7, 4), (7, 8), (7, 12), (9, 4), (9, 8)]:
    N = a + b - 2
    A, rhs, caps = counting([('S', a), ('M', b)], N)
    rec = certify(f'p53_plus1_a{a}_b{b}_N{N}', A, rhs, f'R_cyc(H, M_{b}) <= {N} for every separated caterpillar H of order {a}')
    results.append({'tag': rec['tag'], 'N': N, 'caps': caps, 'established': rec['established'], 'recheck': rec.get('recheck')})
    # (3) Proposition (i) at n = a + b - 3: one layer short, or G one edge short, is impossible
    n = a + b - 3; q = (b - 2) // 2; capG = (a - 2) * n // 2; C2 = n * (n - 1) // 2
    A3 = [[1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0]]
    rec = certify(f'prop_layer_a{a}_b{b}_n{n}', A3, [capG, q - 1, (n - 1) * q, C2],
                  f'n={n}: a layer with <= q-1 = {q-1} blue edges is impossible (every layer has exactly {q})')
    results.append({'tag': rec['tag'], 'established': rec['established'], 'recheck': rec.get('recheck')})
    rec = certify(f'prop_extremal_a{a}_b{b}_n{n}', A3, [capG - 1, q, (n - 1) * q, C2],
                  f'n={n}: |E(G)| <= {capG-1} is impossible (G is extremal, |E(G)| = {capG})')
    results.append({'tag': rec['tag'], 'established': rec['established'], 'recheck': rec.get('recheck')})
# (4) Theorem 1.3, two caterpillars of orders a, b in 2..9: counting at N = R
for a in range(2, 10):
    for b in range(a, 10):
        t = (a % 2) + (b % 2)
        R = (a - 2) + (b - 2) + (1 if t == 2 else 2)
        A, rhs, caps = counting([('S', a), ('S', b)], R)
        if sum(caps) >= R * (R - 1) // 2:
            results.append({'tag': f'thm13_{a}_{b}', 'N': R, 'counting_suffices': False}); continue
        rec = certify(f'thm13_H{a}_H{b}_N{R}', A, rhs, f'R(H_{a}, H_{b}) <= {R} for separated caterpillars of orders {a}, {b}')
        results.append({'tag': rec['tag'], 'N': R, 'caps': caps, 'established': rec['established'], 'recheck': rec.get('recheck')})
json.dump({'calls': CALLS, 'results': results}, open(f'{OUT}/../summary.json', 'w'), indent=1)
print('done', time.time() - t0, CALLS)
print('established', sum(1 for r in results if r.get('established')), 'of', len(results))
print('counting insufficient:', [(r['tag'], r.get('parity_case')) for r in results if r.get('counting_suffices') is False])
print('recheck failures:', [r['tag'] for r in results if r.get('established') and not r.get('recheck')])
E.close()
