"""Drill Menet's operator-space theorems with the Encabulator, graph by graph.

For every graph with |V| <= NMAX and every operator (Der, QCent, Comm, Cent) the A-block system is split into
connected components and each component is sent to the Encabulator:
  core_linear     rank, pivot minor and nullspace over Q (re-verified here with Fractions)
  lattice_smith   Smith form D = U A V over Z (re-verified here: product, unimodularity, divisibility chain)
For |V| <= LEANMAX every linear functional that Menet's theorems force to vanish is certified:
  build_goal -> plan_proof(linear-inconsistency) -> verify_proof -> lean_export   (real field, Lean source)
  lattice_smith(M^T, f)          is f in the integer row lattice?  (then it vanishes over every field)
  lattice_smith([M; f], [0;1], p) if not: an explicit F_p solution with f = 1 (counterexample in char p)
and each vector of Menet's claimed basis is checked as a solution with core_witness_check.
"""
import sys, json, os, time, itertools
from fractions import Fraction
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc
from lie_systems import graphs_upto, system, components, invariants, predicted_dim

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
LEANMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4
OUT = f'{ROOT}/encabulator/results/lie'
os.makedirs(OUT + '/components', exist_ok=True); os.makedirs(OUT + '/functionals', exist_ok=True)
OPS = ('Der', 'QCent', 'Comm', 'Cent')
E = Enc()
CALLS = {}


def call(name, args):
    CALLS[name] = CALLS.get(name, 0) + 1
    r = E.call(name, args)
    if r['isError']:
        raise RuntimeError(f'{name} error: {json.dumps(r)[:500]}')
    return r['result']


def rank_mod(rows, ncols, p=0):
    M = [[Fraction(x) for x in r] if p == 0 else [x % p for x in r] for r in rows]
    rk, col = 0, 0
    for col in range(ncols):
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = (1 / M[rk][col]) if p == 0 else pow(M[rk][col], p - 2, p)
        M[rk] = [x * inv if p == 0 else (x * inv) % p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                f = M[i][col]
                M[i] = [a - f * b if p == 0 else (a - f * b) % p for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return d


def check_smith(A, cert):
    U = [[int(x) for x in r] for r in cert['left']]; V = [[int(x) for x in r] for r in cert['right']]
    d = [int(x) for x in cert['diagonal']]
    D = matmul(matmul(U, A), V)
    ok = all(D[i][j] == (d[i] if i == j and i < len(d) else 0) for i in range(len(D)) for j in range(len(D[0])))
    ok &= abs(det(U)) == 1 and abs(det(V)) == 1
    nz = [x for x in d if x]
    ok &= all(nz[i + 1] % nz[i] == 0 for i in range(len(nz) - 1))
    return ok, [abs(x) for x in nz]


def fr(x):
    return str(x) if not isinstance(x, Fraction) else (str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}')


def var_name(nv, v):
    return f'A[{v // nv}][{v % nv}]'


def claimed(op, nv, edges, I):
    """Menet's description of the A-block solution space: forced functionals and a basis (char 0 / char != 2)."""
    vic, iso = set(I['vic']), set(I['iso'])
    V = lambda w, u: w * nv + u
    forced, basis = [], []
    if op == 'Der':
        for w in range(nv):
            for u in range(nv):
                if (w, u) in vic:
                    basis.append(({V(w, u): 1}, f'E[{w}][{u}] (v{w} <= v{u})'))
                else:
                    forced.append(({V(w, u): 1}, f'A[{w}][{u}] = 0 (N(v{w}) not in N[v{u}])'))
    else:
        for w in range(nv):
            for u in range(nv):
                if w != u and w not in iso:
                    forced.append(({V(w, u): 1}, f'A[{w}][{u}] = 0 (v{w} not isolated)'))
        for (u, v) in edges:
            forced.append(({V(u, u): 1, V(v, v): -1}, f'A[{u}][{u}] = A[{v}][{v}] (edge v{u}v{v})'))
        for w in iso:
            for u in range(nv):
                basis.append(({V(w, u): 1}, f'E[{w}][{u}] (isolated row)'))
        for cc in sorted(map(sorted, __import__('networkx').connected_components(I['G']))):
            if len(cc) >= 2:
                basis.append(({V(u, u): 1 for u in cc}, 'identity on component ' + ','.join(f'v{u}' for u in cc)))
    return forced, basis


summary = []
t0 = time.time()
for name, nv, edges in graphs_upto(NMAX):
    I = invariants(nv, edges)
    g = {'graph': name, 'nv': nv, 'edges': edges, 'leaves': I['leaves'], 'isolated': I['iso'], 'c2': I['c2'],
         'vicinal_pairs': len(I['vic']), 'ops': {}}
    for op in OPS:
        rows, labs = system(op, nv, edges, labels=True)
        comps = components(rows, nv * nv)
        rank_q, invs, comp_out = 0, [], []
        # pack nontrivial components block-diagonally (<= 12 vars and <= 12 rows per Encabulator call)
        blocks, cur = [], []
        for k, (vs, rs) in enumerate(comps):
            if not rs:
                continue
            if cur and (sum(len(comps[j][0]) for j in cur) + len(vs) > 12 or sum(len(comps[j][1]) for j in cur) + len(rs) > 12):
                blocks.append(cur); cur = []
            cur.append(k)
        if cur:
            blocks.append(cur)
        for bi, blk in enumerate(blocks):
            vs = [v for k in blk for v in comps[k][0]]; rs = [r for k in blk for r in comps[k][1]]
            Mc = [[rows[r][v] if any(r in comps[k][1] and v in comps[k][0] for k in blk) else 0 for v in vs] for r in rs]
            assert all(Mc[i][j] == rows[rs[i]][vs[j]] for i in range(len(rs)) for j in range(len(vs)))
            cl = call('core_linear', {'matrix': Mc})
            sm = call('lattice_smith', {'matrix': Mc})
            my_rank = rank_mod(Mc, len(vs))
            kb = cl.get('kernel')
            ok_cl = (cl['rank'] == my_rank) and cl.get('verified', False)
            cols = list(zip(*[[Fraction(x) for x in r] for r in kb])) if kb else []
            ok_cl &= all(sum(Mc[i][j] * c[j] for j in range(len(vs))) == 0 for c in cols for i in range(len(Mc)))
            ok_cl &= len(cols) == len(vs) - my_rank
            ok_sm, d = check_smith(Mc, sm['certificate'])
            ok_sm &= (sm['rank'] == my_rank) and sm.get('verified', False)
            rank_q += my_rank; invs += d
            rec = {'components': blk, 'vars': [var_name(nv, v) for v in vs], 'rows': [labs[r] for r in rs], 'matrix': Mc,
                   'core_linear': cl, 'lattice_smith': sm, 'recheck_core_linear': ok_cl, 'recheck_smith': ok_sm,
                   'invariants': d}
            comp_out.append(rec)
            json.dump(rec, open(f'{OUT}/components/{name}_{op}_b{bi}.json', 'w'))
        dims = {'Q': nv * nv - rank_q}
        for p in (2, 3, 5):
            dims[f'F{p}'] = nv * nv - sum(1 for x in invs if x % p != 0)
        mine = {'Q': nv * nv - rank_mod(rows, nv * nv)}
        for p in (2, 3, 5):
            mine[f'F{p}'] = nv * nv - rank_mod(rows, nv * nv, p)
        pred = {'Q': predicted_dim(op, nv, edges, 0), 'F2': predicted_dim(op, nv, edges, 2),
                'F3': predicted_dim(op, nv, edges, 3), 'F5': predicted_dim(op, nv, edges, 5)}
        torsion = sorted(x for x in invs if x > 1)
        opr = {'equations': len(rows), 'components': len(comps), 'smith_torsion': torsion, 'dims_from_smith': dims,
               'dims_independent': mine, 'dims_menet': pred,
               'all_recheck_ok': all(c['recheck_core_linear'] and c['recheck_smith'] for c in comp_out)}
        # functionals and claimed basis -> proofs (small graphs)
        if nv <= LEANMAX:
            forced, basis = claimed(op, nv, edges, I)
            where = {v: k for k, (vs, rs) in enumerate(comps) for v in vs}
            fres = []
            for fi, (f, desc) in enumerate(forced):
                ks = {where[v] for v in f}
                assert len(ks) == 1
                k = ks.pop(); vs, rs = comps[k]
                Mc = [[rows[r][v] for v in vs] for r in rs]
                frow = [f.get(v, 0) for v in vs]
                A = Mc + [frow]; b = [0] * len(Mc) + [1]
                n = len(vs); m = len(A)
                sysargs = {'variables': n, 'matrix': {'type': 'matrix', 'rows': m, 'columns': n,
                                                      'entries': [[str(x) for x in r] for r in A]},
                           'rhs': {'type': 'vector', 'length': m, 'entries': [str(x) for x in b]}}
                goal = call('build_goal', {'expression': {'predicate': 'linearSystemInconsistent',
                                                          'arguments': {'system': sysargs}}})['goal']
                plan = call('plan_proof', {'family': 'linear-inconsistency', 'goal': goal,
                                           'problem': {'system': {'variables': n, 'matrix': [[str(x) for x in r] for r in A],
                                                                  'rhs': [str(x) for x in b]}}})
                rec = {'graph': name, 'op': op, 'claim': desc, 'vars': [var_name(nv, v) for v in vs],
                       'rows': [labs[r] for r in rs] + ['target functional = 1'], 'goal': goal, 'plan': plan}
                if plan.get('status') == 'established':
                    rec['verify'] = call('verify_proof', {'proof': plan['proof'], 'goal': goal})
                    rec['export'] = call('lean_export', {'proof': plan['proof'], 'goal': goal})
                # integrality: is f in the Z-row lattice of Mc?
                if Mc:
                    MT = [list(col) for col in zip(*Mc)]
                    zs = call('lattice_smith', {'matrix': MT, 'rhs': frow})
                    rec['integer_solve'] = zs['solve']
                    if zs['solve']['status'] == 'solved':
                        y = [int(x) for x in zs['solve']['solution']]
                        rec['char_free'] = all(sum(MT[i][j] * y[j] for j in range(len(y))) == frow[i] for i in range(len(frow)))
                    else:
                        d = int(zs['solve']['divisor']); rec['char_free'] = False; rec['obstruction_index'] = d
                        cex = {}
                        for p in sorted({q for q in range(2, d + 1) if d % q == 0 and all(q % r for r in range(2, q))}):
                            ms = call('lattice_smith', {'matrix': A, 'rhs': b, 'modulus': p})
                            sol = [int(x) for x in ms['solve'].get('solution', [])] if ms['solve']['status'] == 'solved' else None
                            okc = sol is not None and all(sum(A[i][j] * sol[j] for j in range(n)) % p == b[i] % p for i in range(m))
                            cex[p] = {'solve': ms['solve'], 'recheck': okc}
                        rec['char_p_counterexample'] = cex
                else:
                    rec['char_free'] = False; rec['note'] = 'no equations touch this variable'
                rec['established'] = plan.get('status') == 'established' and rec.get('verify', {}).get('status') == 'established'
                fn = f'{name}_{op}_f{fi}'
                json.dump(rec, open(f'{OUT}/functionals/{fn}.json', 'w'))
                fres.append({'id': fn, 'claim': desc, 'established': rec['established'], 'char_free': rec['char_free'],
                             'obstruction_index': rec.get('obstruction_index'),
                             'char_p_counterexample': {p: v['recheck'] for p, v in rec.get('char_p_counterexample', {}).items()}})
            bres = []
            for (bvec, desc) in basis:
                ks = {where[v] for v in bvec}; assert len(ks) == 1
                k = ks.pop(); vs, rs = comps[k]
                if not rs:
                    bres.append({'claim': desc, 'checked': 'no equations (free variable)'}); continue
                Mc = [[rows[r][v] for v in vs] for r in rs]
                w = [bvec.get(v, 0) for v in vs]
                wc = call('core_witness_check', {'matrix': Mc, 'kind': 'solution', 'witness': w, 'rhs': [0] * len(Mc)})
                mine_ok = all(sum(r[j] * w[j] for j in range(len(w))) == 0 for r in Mc)
                bres.append({'claim': desc, 'encabulator': wc, 'recheck': mine_ok})
            opr['functionals'] = fres; opr['basis'] = bres
        g['ops'][op] = opr
    summary.append(g)
    print(name, nv, len(edges), {op: (g['ops'][op]['dims_from_smith'], g['ops'][op]['smith_torsion']) for op in OPS},
          f'{time.time() - t0:.0f}s', flush=True)
json.dump({'nmax': NMAX, 'leanmax': LEANMAX, 'calls': CALLS, 'graphs': summary}, open(f'{OUT}/summary.json', 'w'), indent=1)
print('CALLS', CALLS)
E.close()
