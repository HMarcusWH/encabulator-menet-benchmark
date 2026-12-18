"""A-block linear systems of Menet's operator spaces on n_G (integer coefficients).

Unknown A[i][j] = coefficient of v_i in phi(v_j); column index i*nv + j.
Bracket [v_i, v_k] = c(i,k,e) e with e_{ik} = [v_i, v_k] for i < k.
  Der   : [A v_u, v_v] + [v_u, A v_v] = 0 for non-adjacent u != v   (edges: defines F = A-hat)
  QCent : [A v_j, v_k] - [v_j, A v_k] = 0 for all ordered (j, k), j = k included
  Comm  : QCent rows plus [A v_u, v_u] = 0
  Cent  : [A v_u, v_v] = 0 for non-adjacent (u, v) incl. u = v; QCent row for adjacent (u, v)
Rows equal up to sign are merged and zero rows dropped (row lattice unchanged).
"""
import itertools
import networkx as nx


def graphs_upto(nmax):
    out = []
    for idx, g in enumerate(nx.graph_atlas_g()):
        if 1 <= g.number_of_nodes() <= nmax:
            out.append((f"atlas{idx}", g.number_of_nodes(), sorted(tuple(sorted(e)) for e in g.edges())))
    return out


def bracket(nv, edges):
    eidx = {e: t for t, e in enumerate(edges)}
    def c(i, k, e):
        if i == k:
            return 0
        key = (min(i, k), max(i, k))
        if eidx.get(key) != e:
            return 0
        return 1 if i < k else -1
    return c


def system(op, nv, edges, labels=False):
    edges = [tuple(sorted(e)) for e in edges]
    c = bracket(nv, edges)
    adj = set(edges)
    A = lambda i, j: i * nv + j
    raw = []
    def lhs_rhs(j, k, e, sl, sr):  # sl*[A v_j, v_k] + sr*[v_j, A v_k], coefficient of e
        r = [0] * (nv * nv)
        for i in range(nv):
            r[A(i, j)] += sl * c(i, k, e)
            r[A(i, k)] += sr * c(j, i, e)
        term = {(1, 1): '[Av%d,v%d]+[v%d,Av%d]', (1, -1): '[Av%d,v%d]-[v%d,Av%d]', (1, 0): '[Av%d,v%d]'}[(sl, sr)]
        lab = (term % ((j, k, j, k) if sr else (j, k))) + ' coeff of e%d%d' % edges[e]
        return (r, lab)
    E = range(len(edges))
    if op == 'Der':
        for u, v in itertools.combinations(range(nv), 2):
            if (u, v) not in adj:
                raw += [lhs_rhs(u, v, e, 1, 1) for e in E]
    elif op in ('QCent', 'Comm'):
        for j in range(nv):
            for k in range(nv):
                raw += [lhs_rhs(j, k, e, 1, -1) for e in E]
        if op == 'Comm':
            for u in range(nv):
                raw += [lhs_rhs(u, u, e, 1, 0) for e in E]
    elif op == 'Cent':
        for u in range(nv):
            for v in range(nv):
                if (min(u, v), max(u, v)) in adj:
                    raw += [lhs_rhs(u, v, e, 1, -1) for e in E]
                else:
                    raw += [lhs_rhs(u, v, e, 1, 0) for e in E]
    seen, rows, labs = set(), [], []
    for r, lab in raw:
        if not any(r):
            continue
        s = next(x for x in r if x)
        key = tuple(x if s > 0 else -x for x in r)
        if key not in seen:
            seen.add(key); rows.append(list(key)); labs.append(lab if s > 0 else '-(' + lab + ')')
    return (rows, labs) if labels else rows


def components(rows, nvars):
    """Connected components of the row/variable incidence graph: list of (vars, row indices)."""
    parent = list(range(nvars))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for r in rows:
        nz = [i for i, x in enumerate(r) if x]
        for a in nz[1:]:
            parent[find(a)] = find(nz[0])
    comp = {}
    for v in range(nvars):
        comp.setdefault(find(v), []).append(v)
    out = []
    for root, vs in sorted(comp.items(), key=lambda t: t[1][0]):
        rs = [ri for ri, r in enumerate(rows) if any(r[v] for v in vs)]
        out.append((vs, rs))
    return out


def invariants(nv, edges):
    G = nx.Graph(); G.add_nodes_from(range(nv)); G.add_edges_from(edges)
    N = {v: set(G[v]) for v in G}
    vic = [(w, u) for w in range(nv) for u in range(nv) if N[w] <= N[u] | {u}]
    iso = [v for v in range(nv) if not N[v]]
    c2 = sum(1 for cc in nx.connected_components(G) if len(cc) >= 2)
    leaves = [v for v in range(nv) if len(N[v]) == 1]
    return dict(vic=vic, iso=iso, c2=c2, leaves=leaves, N=N, G=G)


def predicted_dim(op, nv, edges, p=0):
    I = invariants(nv, edges)
    if op == 'Der':
        return len(I['vic'])
    base = I['c2'] + len(I['iso']) * nv
    if op == 'QCent' and p == 2:
        return base + len(I['leaves'])
    return base


if __name__ == '__main__':
    import sys
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    for name, nv, edges in graphs_upto(nmax):
        line = [name, nv, len(edges)]
        for op in ('Der', 'QCent', 'Comm', 'Cent'):
            rows = system(op, nv, edges)
            comps = components(rows, nv * nv)
            big = max((len(vs), len(rs)) for vs, rs in comps)
            line.append(f"{op}:{len(rows)}r maxcomp{big}")
        print(*line)
