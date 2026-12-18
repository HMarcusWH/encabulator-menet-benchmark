"""Real Encabulator MCP calls on the Dani-Mainkar quasi-centroid systems.

(1) lattice_hermite / lattice_smith (integer, <=12x12): Smith invariants of the A-block QCent
    system for |V|<=3. dim_{F_p} - dim_Q = #(invariant factors divisible by p), for EVERY prime p.
(2) core_linear (rational, <=24x24): certified A-block nullity over Q for |V|=4.
Every certificate returned by the server is re-checked here with plain integer arithmetic.
Then full dim QCent = nullity(A) + |V||E| (block V->E) + |E|^2 (block E->E) + |E|*#isolated
(block E->V) is compared with the independent checker lie_ops.py over Q, F_2, F_3, F_(2^31-1).
"""
import sys, json
from fractions import Fraction
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc
import networkx as nx

data = json.load(open(f'{ROOT}/lie/results/qcent_ablock.json'))
recs = json.load(open(f'{ROOT}/lie/results/lie_ops_n6_p2-3-2147483647.json'))['records']
recsQ = json.load(open(f'{ROOT}/lie/results/lie_ops_n6_p0.json'))['records']
e = Enc()


def mm(A, B):
    return [[sum(Fraction(A[i][k]) * Fraction(B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def as_int(M):
    return [[int(x) for x in row] for row in M]


def hermite(M):
    r = e.call('lattice_hermite', {'matrix': M})
    assert not r['isError'] and r['result']['verified'], r
    c = r['result']['certificate']
    U, Ui, H = as_int(c['left']), as_int(c['left_inverse']), as_int(c['form'])
    assert mm(U, M) == [[Fraction(x) for x in row] for row in H]      # H = U A
    assert mm(U, Ui) == [[Fraction(x) for x in row] for row in ident(len(U))]  # U unimodular
    return [row for row in H if any(row)]


def smith(M):
    r = e.call('lattice_smith', {'matrix': M})
    assert not r['isError'] and r['result']['verified'], r
    c = r['result']['certificate']
    U, Ui, V, Vi = (as_int(c[k]) for k in ('left', 'left_inverse', 'right', 'right_inverse'))
    d = [int(x) for x in c['diagonal']]
    D = mm(mm(U, M), V)
    for i in range(len(D)):
        for j in range(len(D[0])):
            assert D[i][j] == (d[i] if i == j and i < len(d) else 0)
    assert mm(U, Ui) == [[Fraction(x) for x in row] for row in ident(len(U))]
    assert mm(V, Vi) == [[Fraction(x) for x in row] for row in ident(len(V))]
    assert all(d[i + 1] % d[i] == 0 for i in range(len(d) - 1) if d[i])
    return [x for x in d if x]


def lookup(nv, edges, rs):
    G = nx.Graph(); G.add_nodes_from(range(nv)); G.add_edges_from(edges)
    out = {}
    for r in rs:
        if r['n'] != nv or len(r['edges']) != len(edges):
            continue
        H = nx.Graph(); H.add_nodes_from(range(nv)); H.add_edges_from(r['edges'])
        if nx.is_isomorphic(G, H):
            out[r['p']] = r['QCent']
    return out


report = {}
for name, g in data.items():
    nv, E, M = g['nv'], g['edges'], g['matrix']
    ncol = nv * nv
    isolated = sum(1 for v in range(nv) if all(v not in ed for ed in E))
    rest = nv * len(E) + len(E) ** 2 + len(E) * isolated
    row = dict(rows=len(M), cols=ncol, leaves=g['leaves'])
    if ncol <= 12:
        # reduce rows to a lattice basis with chained Hermite forms (row lattice preserved)
        basis = []
        todo = M[:]
        while todo or len(basis) > 12:
            take = 12 - len(basis)
            chunk, todo = todo[:take], todo[take:]
            basis = hermite(basis + chunk)
            if not todo:
                break
        inv = smith(basis) if len(basis) <= 12 else None
        row['enc_smith'] = inv
        row['own_smith_agrees'] = inv == [x for x in g['own_invariants'] if x]
        rankQ = len(inv)
        row['twos'] = sum(1 for x in inv if x % 2 == 0)
        row['odd_torsion'] = [x for x in inv if x > 1 and x % 2]
        nullQ = ncol - rankQ
        nullp = {p: ncol - sum(1 for x in inv if x % p) for p in (2, 3, 2147483647)}
    else:
        sub = M[:24]
        r = e.call('core_linear', {'matrix': sub})
        assert not r['isError'] and r['result']['verified'], r
        K = [[Fraction(x) for x in rowk] for rowk in r['result']['kernel']]
        k = len(K[0]) if K else 0
        # every kernel vector must satisfy ALL rows (including rows beyond 24)
        for j in range(k):
            for rowM in M:
                assert sum(Fraction(a) * K[i][j] for i, a in enumerate(rowM)) == 0
        row['enc_rank_first24'] = r['result']['rank']
        nullQ = k
        nullp = {}
    row['dimQCent_Q_pred'] = nullQ + rest
    row['dimQCent_p_pred'] = {p: v + rest for p, v in nullp.items()}
    row['checker'] = {**{'Q': lookup(nv, E, recsQ).get(0)}, **{p: v for p, v in lookup(nv, E, recs).items()}}
    report[name] = row
    print(name, json.dumps(row), flush=True)
json.dump(report, open(f'{ROOT}/encabulator/results/early/enc_lie.json', 'w'), indent=1, default=str)
