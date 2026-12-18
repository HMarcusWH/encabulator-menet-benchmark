"""Integer matrix of the quasi-centroid condition [phi x, y] = [x, phi y] on n_G, restricted to the
V->V block A (the only block whose equations can carry torsion; see report).
Unknowns A[i][j] = coefficient of v_i in phi(v_j), column index i*|V|+j.
Equation for ordered (j,k) and edge component e:  sum_i A[i][j] c(i,k,e) - sum_i A[i][k] c(j,i,e) = 0,
where [v_i, v_k] = sum_e c(i,k,e) e.  Rows equal up to sign are merged (row lattice unchanged).
Also returns this script's own Smith invariants (independent of the Encabulator) for cross-checking.
"""
import sys, json, itertools
from fractions import Fraction
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root


def ablock(nv, edges):
    edges = [tuple(sorted(e)) for e in edges]
    eidx = {e: t for t, e in enumerate(edges)}

    def c(i, k, e):  # coefficient of edge e in [v_i, v_k], with [v_i,v_k] = e_{ik} for i<k
        if i == k:
            return 0
        key = (min(i, k), max(i, k))
        if key != edges[e]:
            return 0
        return 1 if i < k else -1
    rows = set()
    out = []
    for j in range(nv):
        for k in range(nv):
            for e in range(len(edges)):
                r = [0] * (nv * nv)
                for i in range(nv):
                    r[i * nv + j] += c(i, k, e)
                    r[i * nv + k] -= c(j, i, e)
                if not any(r):
                    continue
                s = next(x for x in r if x)
                key = tuple(x if s > 0 else -x for x in r)
                if key not in rows:
                    rows.add(key); out.append(list(key))
    return out


def smith_invariants(M):
    """invariant factors via repeated gcd elimination (plain integer Smith algorithm)."""
    A = [row[:] for row in M]
    m, n = len(A), len(A[0]) if A else 0
    inv = []
    t = 0
    while t < min(m, n):
        nz = [(abs(A[i][j]), i, j) for i in range(t, m) for j in range(t, n) if A[i][j]]
        if not nz:
            break
        _, pi, pj = min(nz)
        A[t], A[pi] = A[pi], A[t]
        for row in A:
            row[t], row[pj] = row[pj], row[t]
        done = False
        while not done:
            done = True
            for i in range(t + 1, m):
                if A[i][t]:
                    q = A[i][t] // A[t][t]
                    A[i] = [a - q * b for a, b in zip(A[i], A[t])]
                    if A[i][t]:
                        A[t], A[i] = A[i], A[t]; done = False
            for j in range(t + 1, n):
                if A[t][j]:
                    q = A[t][j] // A[t][t]
                    for row in A:
                        row[j] -= q * row[t]
                    if A[t][j]:
                        for row in A:
                            row[t], row[j] = row[j], row[t]
                        done = False
            if done:
                bad = [(i, j) for i in range(t + 1, m) for j in range(t + 1, n) if A[i][j] % A[t][t]]
                if bad:
                    i, _ = bad[0]
                    A[t] = [a + b for a, b in zip(A[t], A[i])]; done = False
        inv.append(abs(A[t][t])); t += 1
    return inv


GRAPHS = {
    'K2': (2, [(0, 1)]),
    'K2+K1': (3, [(0, 1)]),
    'P3': (3, [(0, 1), (1, 2)]),
    'K3': (3, [(0, 1), (1, 2), (0, 2)]),
    'P4': (4, [(0, 1), (1, 2), (2, 3)]),
    'S4': (4, [(0, 1), (0, 2), (0, 3)]),
    'C4': (4, [(0, 1), (1, 2), (2, 3), (0, 3)]),
    'K4': (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
    'paw': (4, [(0, 1), (1, 2), (0, 2), (2, 3)]),
    '2K2': (4, [(0, 1), (2, 3)]),
}

if __name__ == '__main__':
    res = {}
    for name, (nv, E) in GRAPHS.items():
        M = ablock(nv, E)
        deg = [0] * nv
        for x, y in E:
            deg[x] += 1; deg[y] += 1
        inv = smith_invariants(M)
        res[name] = dict(nv=nv, edges=E, rows=len(M), cols=nv * nv, matrix=M, own_invariants=inv,
                         leaves=sum(1 for d in deg if d == 1))
        print(name, 'rows', len(M), 'cols', nv * nv, 'invariants', inv, 'leaves', res[name]['leaves'])
    json.dump(res, open(f'{ROOT}/lie/results/qcent_ablock.json', 'w'))
