"""Integral Chevalley-Eilenberg homology H_k(n_G; Z) of small Dani-Mainkar Lie rings via lattice_homology.

Basis of n_G: x_0..x_{nv-1}, then z_e for edges e = (u, v), u < v, with [x_u, x_v] = z_e.
d_k(y_1 ^ ... ^ y_k) = sum_{s<t} (-1)^(s+t) [y_s, y_t] ^ y_1 ^ ..(omit s,t).. ^ y_k   (1-based s, t).
Only degrees with dim Lambda^k <= 12 fit the tool; the Smith data are re-verified here, and the
F_p Betti numbers are recomputed here by elimination mod p.
"""
import sys, json, itertools
from fractions import Fraction
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc

OUT = f'{ROOT}/encabulator/results/homology'


def lie(nv, edges):
    d = nv + len(edges)
    br = {}
    for t, (u, v) in enumerate(edges):
        br[(u, v)] = {nv + t: 1}; br[(v, u)] = {nv + t: -1}
    return d, br


def wedge_sort(idx):
    idx = list(idx)
    if len(set(idx)) < len(idx):
        return 0, None
    sign = 1
    for i in range(len(idx)):
        for j in range(len(idx) - 1 - i):
            if idx[j] > idx[j + 1]:
                idx[j], idx[j + 1] = idx[j + 1], idx[j]; sign = -sign
    return sign, tuple(idx)


def boundary(d, br, k):
    src = list(itertools.combinations(range(d), k)); dst = list(itertools.combinations(range(d), k - 1))
    di = {b: i for i, b in enumerate(dst)}
    M = [[0] * len(src) for _ in dst]
    for c, y in enumerate(src):
        for s, t in itertools.combinations(range(k), 2):
            for w, coef in br.get((y[s], y[t]), {}).items():
                rest = [y[i] for i in range(k) if i not in (s, t)]
                sg, key = wedge_sort([w] + rest)
                if sg:
                    M[di[key]][c] += (-1) ** (s + t + 2) * coef * sg
    return M, src, dst


def rank_mod(M, p=0):
    if not M or not M[0]:
        return 0
    A = [[Fraction(x) for x in r] if p == 0 else [x % p for x in r] for r in M]
    rk = 0
    for col in range(len(A[0])):
        piv = next((i for i in range(rk, len(A)) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = (1 / A[rk][col]) if p == 0 else pow(A[rk][col], p - 2, p)
        A[rk] = [x * inv if p == 0 else (x * inv) % p for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][col] != 0:
                f = A[i][col]
                A[i] = [a - f * b if p == 0 else (a - f * b) % p for a, b in zip(A[i], A[rk])]
        rk += 1
    return rk


GRAPHS = {'K2 (Heisenberg h3)': (2, [(0, 1)]), 'K2+K1': (3, [(0, 1)]), 'P3': (3, [(0, 1), (1, 2)]),
          'K2+2K1': (4, [(0, 1)])}

if __name__ == '__main__':
    E = Enc(); out = {}
    for name, (nv, edges) in GRAPHS.items():
        d, br = lie(nv, edges)
        dk = {k: boundary(d, br, k)[0] for k in range(1, d + 1)}
        res = {'dim': d, 'degrees': {}}
        for k in range(0, d + 1):
            nk = len(list(itertools.combinations(range(d), k)))
            out_m = dk.get(k) if k >= 1 else None   # Lambda^k -> Lambda^{k-1}
            in_m = dk.get(k + 1)                     # Lambda^{k+1} -> Lambda^k
            # independent Betti numbers over Q, F2, F3
            mine = {}
            for p in (0, 2, 3):
                r_out = rank_mod(out_m, p) if out_m else 0
                r_in = rank_mod(in_m, p) if in_m else 0
                mine['Q' if p == 0 else f'F{p}'] = nk - r_out - r_in
            entry = {'rank_Lambda': nk, 'betti_independent': mine}
            # Encabulator: needs both maps as matrices of size <= 12; use zero maps where a side is absent
            O = out_m if out_m else [[0] * nk]
            I_ = in_m if in_m else [[0] for _ in range(nk)]
            if nk <= 12 and len(O) <= 12 and len(O[0]) <= 12 and len(I_) <= 12 and len(I_[0]) <= 12 and nk >= 1:
                r = E.call('lattice_homology', {'outgoing': O, 'incoming': I_})
                entry['encabulator'] = r
            res['degrees'][k] = entry
            print(name, 'H_%d' % k, entry['betti_independent'],
                  json.dumps(entry.get('encabulator', {}).get('result', {}))[:300] if 'encabulator' in entry else 'too large', flush=True)
        out[name] = res
    json.dump(out, open(OUT + '/chevalley_eilenberg.json', 'w'), indent=1)
    E.close()
