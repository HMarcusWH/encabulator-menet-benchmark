#!/usr/bin/env python3
"""Re-check every certificate in this repository without the Encabulator, Lean or a SAT solver.

Python 3.9+ standard library only. Exact integer and rational arithmetic throughout.
The A-block equations of each graph are regenerated here from the bracket of n_G by code
written separately from lie/checker/lie_systems.py, so the check also ties every certified
matrix to the graph it is claimed to belong to.

    python3 scripts/recheck_offline.py            # everything
    python3 scripts/recheck_offline.py lie ramsey # chosen sections

Sections:
  lie-components   428 Smith/rank/kernel certificates; rows = the graph's A-block equations
  lie-dimensions   dims over Q, F2, F3, F5 from the Smith diagonals vs Menet's closed forms
  lie-functionals  550 inconsistency certificates, integer-lattice solves, mod-2 counterexamples
  lean-exports     exported Lean files = server output byte for byte; statements = certified matrices
  ramsey-lp        120 Farkas certificates; each LP re-derived from the paper's counting bounds
  ramsey-feasible  16 feasible points in the parity cases of Theorem 1.5
  colourings       31 explicit colourings for Problem 5.3, by exhaustive embedding search
  connectivity     33 spanning-tree / cut certificates vs centroid dimension
"""
import itertools
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / 'encabulator' / 'results'
EXP = ROOT / 'encabulator' / 'lean' / 'exports'
CERT = ROOT / 'ramsey' / 'certificates'


class Tally:
    def __init__(self):
        self.ok, self.bad = {}, {}

    def check(self, section, cond, what):
        if cond:
            self.ok[section] = self.ok.get(section, 0) + 1
        else:
            self.bad.setdefault(section, []).append(what)
        return cond


T = Tally()
load = lambda p: json.load(open(p, encoding='utf-8'))


# ------------------------------------------------------------------ exact linear algebra
def mat(M):
    return [[int(x) for x in r] for r in M]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def is_id(M):
    return all(M[i][j] == (1 if i == j else 0) for i in range(len(M)) for j in range(len(M)))


def rank_q(M):
    M = [[Fraction(x) for x in r] for r in M]
    r = 0
    cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


# ------------------------------------------------------------------ A-block equations, from the bracket
def ablock_equations(op, nv, edges):
    """Set of A-block equations (as tuples over the nv*nv unknowns A[i][j], index i*nv+j),
    normalised up to sign, for the operator space `op` on n_G.

    phi(v_j) = sum_i A[i][j] v_i + (E-part); the E-part is central, so it drops out of every
    bracket [phi(v_j), v_k]. [v_i, v_k] = +z_ik if i<k and ik is an edge, -z_ki if i>k, else 0.
    """
    edges = [tuple(sorted(e)) for e in edges]
    E = {e: t for t, e in enumerate(edges)}

    def br(i, k):  # [v_i, v_k] as {edge index: coefficient}
        if i == k or (min(i, k), max(i, k)) not in E:
            return {}
        return {E[(min(i, k), max(i, k))]: (1 if i < k else -1)}

    def phi_bracket_left(j, k):  # [phi v_j, v_k] as {edge: {unknown: coeff}}
        out = {}
        for i in range(nv):
            for e, s in br(i, k).items():
                out.setdefault(e, {})[i * nv + j] = out.get(e, {}).get(i * nv + j, 0) + s
        return out

    def phi_bracket_right(j, k):  # [v_j, phi v_k]
        out = {}
        for i in range(nv):
            for e, s in br(j, i).items():
                out.setdefault(e, {})[i * nv + k] = out.get(e, {}).get(i * nv + k, 0) + s
        return out

    def combine(*terms):  # terms: (sign, {edge: {unknown: coeff}}) -> one equation per edge
        eqs = {}
        for sign, t in terms:
            for e, d in t.items():
                row = eqs.setdefault(e, [0] * (nv * nv))
                for u, c in d.items():
                    row[u] += sign * c
        return list(eqs.values())

    adj = set(edges)
    eqs = []
    if op == 'Der':  # phi[x,y] = [phi x,y] + [x,phi y]; for non-adjacent u != v the left side is 0
        for u, v in itertools.combinations(range(nv), 2):
            if (u, v) not in adj:
                eqs += combine((1, phi_bracket_left(u, v)), (1, phi_bracket_right(u, v)))
    elif op in ('QCent', 'Comm'):  # [phi x, y] = [x, phi y]; Comm adds [phi x, x] = 0
        for j in range(nv):
            for k in range(nv):
                eqs += combine((1, phi_bracket_left(j, k)), (-1, phi_bracket_right(j, k)))
        if op == 'Comm':
            for u in range(nv):
                eqs += combine((1, phi_bracket_left(u, u)))
    elif op == 'Cent':  # phi[x,y] = [phi x, y] = [x, phi y]; [v_u, v_v] = 0 unless adjacent
        for u in range(nv):
            for v in range(nv):
                if (min(u, v), max(u, v)) in adj:
                    eqs += combine((1, phi_bracket_left(u, v)), (-1, phi_bracket_right(u, v)))
                else:
                    eqs += combine((1, phi_bracket_left(u, v)))
    out = set()
    for r in eqs:
        if any(r):
            s = next(x for x in r if x)
            out.add(tuple(x if s > 0 else -x for x in r))
    return out


def norm_sign(r):
    s = next((x for x in r if x), 1)
    return tuple(x if s > 0 else -x for x in r)


def var_index(label, nv):
    m = re.fullmatch(r'A\[(\d+)\]\[(\d+)\]', label)
    return int(m.group(1)) * nv + int(m.group(2))


def expand(row, var_labels, nv):
    full = [0] * (nv * nv)
    for x, lab in zip(row, var_labels):
        full[var_index(lab, nv)] += int(x)
    return tuple(full)


def menet_dim(op, nv, edges, p):
    """Menet's closed forms for the A-block (char != 2), with the char-2 QCent correction."""
    N = {v: set() for v in range(nv)}
    for a, b in edges:
        N[a].add(b); N[b].add(a)
    if op == 'Der':
        return sum(1 for w in range(nv) for u in range(nv) if N[w] <= N[u] | {u})
    iso = [v for v in range(nv) if not N[v]]
    seen, c2 = set(), 0
    for s in range(nv):
        if s in seen:
            continue
        comp, stack = {s}, [s]
        while stack:
            x = stack.pop()
            for y in N[x]:
                if y not in comp:
                    comp.add(y); stack.append(y)
        seen |= comp
        c2 += len(comp) >= 2
    leaves = [v for v in range(nv) if len(N[v]) == 1]
    return c2 + len(iso) * nv + (len(leaves) if (op == 'QCent' and p == 2) else 0)


# ------------------------------------------------------------------ Lean statement parsing
NUM = re.compile(r'\((-?\d+(?:/\d+)?) : ℝ\)')


def lean_def(text, name):
    m = re.search(r'^def ' + name + r' : (.*?) := (.*)$', text, re.M)
    if not m:
        return None
    typ, body = m.group(1), m.group(2)
    nums = [Fraction(x) for x in NUM.findall(body)]
    dims = [int(x) for x in re.findall(r'Fin (\d+)', typ)]
    if typ.startswith('Matrix'):
        r, c = dims
        return [nums[i * c:(i + 1) * c] for i in range(r)] if len(nums) == r * c else None
    return nums


def check_export(section, rid, record, expdir, kind):
    """The committed .lean files equal the server's lean_export output, state the certified
    object, contain no escape hatches, and compiled with standard axioms only."""
    files = record['export']['files']
    for fn, content in files.items():
        p = expdir / fn
        T.check(section, p.exists() and p.read_text(encoding='utf-8') == content, f'{rid}: {fn} differs from export')
    exp, con = files['EncabulatorExpected.lean'], files['EncabulatorConsumer.lean']
    T.check(section, not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom ', exp + con, re.M), f'{rid}: escape hatch')
    T.check(section, 'theorem checked : EncabulatorExpected.Statement' in con, f'{rid}: consumer theorem missing')
    stmt = re.search(r'def Statement : Prop :=([\s\S]*?)\n\nend', exp).group(1).split()
    stmt = ' '.join(stmt)
    if kind == 'system':
        sysd = record['goal']['system']
        M, b = [[Fraction(x) for x in r] for r in sysd['matrix']], [Fraction(x) for x in sysd['rhs']]
        T.check(section, lean_def(exp, 'inputMatrix') == M and lean_def(exp, 'rhs') == b, f'{rid}: Lean matrix != goal')
        T.check(section, stmt == f'¬ ∃ x : Fin {sysd["variables"]} → ℝ, inputMatrix *ᵥ x = rhs', f'{rid}: statement form')
    else:
        prob = record['goal']['problem']
        A, b = [[Fraction(x) for x in r] for r in prob['constraints']], [Fraction(x) for x in prob['rhs']]
        T.check(section, lean_def(exp, 'constraints') == A and lean_def(exp, 'rhs') == b, f'{rid}: Lean LP != goal')
        n = len(A[0])
        if kind == 'infeasible':
            want = f'¬ ∃ x : Fin {n} → ℝ, (∀ j, 0 ≤ x j) ∧ constraints *ᵥ x = rhs'
        else:
            T.check(section, lean_def(exp, 'targetPoint') == [Fraction(x) for x in record['goal']['point']], f'{rid}: point')
            want = (f'(∀ j, 0 ≤ targetPoint j) ∧ constraints *ᵥ targetPoint = rhs ∧ objective ⬝ᵥ targetPoint = targetValue ∧ '
                    f'∀ q : Fin {n} → ℝ, (∀ j, 0 ≤ q j) → constraints *ᵥ q = rhs → targetValue ≤ objective ⬝ᵥ q')
        T.check(section, stmt == want, f'{rid}: statement form')
    cj = expdir / 'compile.json'
    rec = load(cj) if cj.exists() else {}
    T.check('lean-compile-logs', rec.get('expected_rc') == 0 and rec.get('consumer_rc') == 0, f'{rid}: compile rc')
    log = (expdir / 'consumer.log').read_text() if (expdir / 'consumer.log').exists() else ''
    T.check('lean-compile-logs',
            "'EncabulatorConsumer.checked' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
            f'{rid}: axioms line')


# ------------------------------------------------------------------ sections
def lie_components():
    S = load(RES / 'lie' / 'summary.json')
    graphs = {g['graph']: g for g in S['graphs']}
    by = {}
    for p in sorted((RES / 'lie' / 'components').glob('*.json')):
        gname, op, _ = p.stem.split('_')
        by.setdefault((gname, op), []).append(p)
    T.check('lie-components', set(by) <= {(g, op) for g in graphs for op in ('Der', 'QCent', 'Comm', 'Cent')}, 'unknown files')
    for gname, op in sorted((g, op) for g in graphs for op in ('Der', 'QCent', 'Comm', 'Cent')):
        paths = by.get((gname, op), [])  # no file: the system has no equations
        g = graphs[gname]
        nv, edges = g['nv'], [tuple(e) for e in g['edges']]
        gen = ablock_equations(op, nv, edges)
        covered = set()
        diag_all = []
        for p in paths:
            c = load(p)
            rid = p.stem
            M = mat(c['matrix'])
            sm = c['lattice_smith']['certificate']
            U, Ui, V, Vi = mat(sm['left']), mat(sm['left_inverse']), mat(sm['right']), mat(sm['right_inverse'])
            d = [int(x) for x in sm['diagonal']]
            D = mul(mul(U, M), V)
            T.check('lie-components', is_id(mul(U, Ui)) and is_id(mul(Ui, U)) and is_id(mul(V, Vi)) and is_id(mul(Vi, V)),
                    f'{rid}: U, V not unimodular')
            T.check('lie-components', all(D[i][j] == (d[i] if i == j and i < len(d) else 0)
                                          for i in range(len(D)) for j in range(len(D[0]))), f'{rid}: UMV != D')
            nz = [x for x in d if x]
            T.check('lie-components', all(x > 0 for x in nz) and all(nz[i + 1] % nz[i] == 0 for i in range(len(nz) - 1)),
                    f'{rid}: divisibility chain')
            r = rank_q(M)
            T.check('lie-components', r == len(nz) == c['core_linear']['rank'] == c['lattice_smith']['rank'], f'{rid}: rank')
            kb = c['core_linear']['kernel']  # n x k: column t is the t-th kernel vector
            K = [[Fraction(x) for x in col] for col in zip(*kb)] if kb and kb[0] else []
            T.check('lie-components', len(K) == len(M[0]) - r and (not K or rank_q(K) == len(K)) and
                    all(sum(M[i][j] * k[j] for j in range(len(k))) == 0 for k in K for i in range(len(M))),
                    f'{rid}: kernel basis')
            for row in M:  # every certified row is an A-block equation of this graph
                e = norm_sign(expand(row, c['vars'], nv))
                T.check('lie-components', e in gen, f'{rid}: row is not an equation of {gname}/{op}')
                covered.add(e)
            diag_all += nz
        T.check('lie-components', covered == gen, f'{gname}/{op}: components do not cover all equations')
        # ---- dimensions from the Smith diagonals, vs Menet and vs the recorded values
        rec = g['ops'][op]
        for F, p in (('Q', 0), ('F2', 2), ('F3', 3), ('F5', 5)):
            dim = nv * nv - sum(1 for x in diag_all if p == 0 or x % p)
            T.check('lie-dimensions', dim == menet_dim(op, nv, edges, p) == rec['dims_from_smith'][F] ==
                    rec['dims_independent'][F], f'{gname}/{op}/{F}: dim {dim}')
        T.check('lie-dimensions', sorted(x for x in diag_all if x != 1) == sorted(int(x) for x in rec['smith_torsion']),
                f'{gname}/{op}: torsion')
        if op == 'QCent':
            nleaves = len(g['leaves'])
            T.check('lie-dimensions', sorted(x for x in diag_all if x != 1) == [2] * nleaves,
                    f'{gname}: QCent torsion != one 2 per leaf')
        else:
            T.check('lie-dimensions', all(x == 1 for x in diag_all), f'{gname}/{op}: unexpected torsion')
    T.check('lie-dimensions', len(graphs) == 52, f'{len(graphs)} graphs')
    return graphs


def target_row(claim, var_labels, nv):
    if not all(lab in var_labels for lab in re.findall(r'A\[\d+\]\[\d+\]', claim)):
        return None
    m = re.match(r'A\[(\d+)\]\[(\d+)\] = 0', claim)
    if m:
        t = [0] * len(var_labels)
        t[var_labels.index(f'A[{m.group(1)}][{m.group(2)}]')] = 1
        return t
    m = re.match(r'A\[(\d+)\]\[\1\] = A\[(\d+)\]\[\2\]', claim)
    if m:
        t = [0] * len(var_labels)
        u, v = m.group(1), m.group(2)
        t[var_labels.index(f'A[{u}][{u}]')] += 1
        t[var_labels.index(f'A[{v}][{v}]')] -= 1
        return t
    return None


def lie_functionals(graphs):
    n_cf = n_ncf = 0
    for p in sorted((RES / 'lie' / 'functionals').glob('*.json')):
        f = load(p)
        rid = p.stem
        g = graphs[f['graph']]
        nv, edges = g['nv'], [tuple(e) for e in g['edges']]
        gen = ablock_equations(f['op'], nv, edges)
        sysd = f['goal']['system']
        M = [[Fraction(x) for x in r] for r in sysd['matrix']]
        b = [Fraction(x) for x in sysd['rhs']]
        T.check('lie-functionals', f['goal']['type'] == 'linearSystemInconsistent' and b == [0] * (len(b) - 1) + [1],
                f'{rid}: goal shape')
        # equations of G restricted to the block (exact: an expanded row is a whole equation of G)
        for row in M[:-1]:
            T.check('lie-functionals', norm_sign(expand(row, f['vars'], nv)) in gen, f'{rid}: row not an equation of G')
        tr = target_row(f['claim'], f['vars'], nv)
        T.check('lie-functionals', tr is not None and [Fraction(x) for x in tr] == M[-1], f'{rid}: target row != claim')
        # the claim is one Menet's theorems force
        m = re.match(r'A\[(\d+)\]\[(\d+)\] = 0', f['claim'])
        N = {v: set() for v in range(nv)}
        for a, c in edges:
            N[a].add(c); N[c].add(a)
        if m:
            w, u = int(m.group(1)), int(m.group(2))
            forced = (not (N[w] <= N[u] | {u})) if f['op'] == 'Der' else (bool(N[w]) and u != w)
        else:
            u, v = map(int, re.match(r'A\[(\d+)\]\[\1\] = A\[(\d+)\]', f['claim']).groups())
            forced = v in N[u]
        T.check('lie-functionals', forced, f'{rid}: claim not among the forced coordinates')
        # left obstruction y: y M = 0, y . b != 0  (=> no real, rational or integer solution)
        y = [Fraction(x) for x in f['plan']['proof']['steps'][-1]['witness']['left']]
        T.check('lie-functionals', all(sum(y[i] * M[i][j] for i in range(len(M))) == 0 for j in range(len(M[0]))) and
                sum(y[i] * b[i] for i in range(len(b))) != 0, f'{rid}: obstruction')
        T.check('lie-functionals', f['verify']['status'] == 'established', f'{rid}: server replay')
        # characteristic: integer row-lattice membership, or a mod-2 counterexample
        Ms, t = [[int(x) for x in r] for r in M[:-1]], [int(x) for x in M[-1]]
        isv = f['integer_solve']
        if isv['status'] == 'solved':
            z = [int(x) for x in isv['solution']]
            T.check('lie-functionals', f['char_free'] and
                    all(sum(z[i] * Ms[i][j] for i in range(len(Ms))) == t[j] for j in range(len(t))),
                    f'{rid}: integer combination')
            n_cf += 1
        else:
            x = [int(v) for v in f['char_p_counterexample']['2']['solve']['solution']]
            ok = all(sum(r[j] * x[j] for j in range(len(x))) % 2 == 0 for r in Ms) and sum(t[j] * x[j] for j in range(len(x))) % 2 == 1
            leaf = f['op'] == 'QCent' and m is not None and len(N[w]) == 1 and u in N[w]
            T.check('lie-functionals', ok and not f['char_free'] and leaf, f'{rid}: mod-2 counterexample / leaf entry')
            n_ncf += 1
        check_export('lean-exports', rid, f, EXP / 'lie' / rid, 'system')
    T.check('lie-functionals', (n_cf, n_ncf) == (530, 20), f'char-free split {n_cf}/{n_ncf}')


def star_nested_value(as_, bs):  # Theorem 1.5
    t1 = sum(a % 2 for a in as_); t2 = sum(1 for b in bs if b % 4 == 0)
    base = sum(a - 2 for a in as_) + sum(b - 2 for b in bs)
    if t1 == 0:
        return base + 2
    return base + (1 if t1 % 2 == 0 or t2 else 2)


def counting_lp(colours, N):
    caps = [((a - 2) * N) // 2 if t == 'S' else N * (a // 2 - 1) for t, a in colours]  # Thm 2.7, Lemma 4.1
    k = len(colours)
    A = [[1 if c in (j, k + j) else 0 for c in range(2 * k)] for j in range(k)] + [[1] * k + [0] * k]
    return A, caps + [N * (N - 1) // 2], caps


def ramsey_lp():
    for p in sorted((RES / 'ramsey' / 'lp').glob('*.json')):
        r = load(p)
        tag = p.stem
        m = re.fullmatch(r'thm15_S(\d+)_M(\d+)_N(\d+)', tag)
        if m:
            a, b, N = map(int, m.groups())
            T.check('ramsey-lp', N == star_nested_value([a], [b]) and not (a % 2 and b % 4 == 0), f'{tag}: N or parity')
            A, rhs, _ = counting_lp([('S', a), ('M', b)], N)
        elif re.fullmatch(r'thm13_H(\d+)_H(\d+)_N(\d+)', tag):
            a, b, N = map(int, re.fullmatch(r'thm13_H(\d+)_H(\d+)_N(\d+)', tag).groups())
            t = a % 2 + b % 2  # Burr-Roberts: theta = 1 iff the number of odd orders is positive and even
            T.check('ramsey-lp', N == (a - 2) + (b - 2) + (1 if t == 2 else 2), f'{tag}: N')
            A, rhs, _ = counting_lp([('S', a), ('S', b)], N)
        elif re.fullmatch(r'p53_plus1_a(\d+)_b(\d+)_N(\d+)', tag):
            a, b, N = map(int, re.fullmatch(r'p53_plus1_a(\d+)_b(\d+)_N(\d+)', tag).groups())
            T.check('ramsey-lp', N == a + b - 2, f'{tag}: N')
            A, rhs, _ = counting_lp([('S', a), ('M', b)], N)
        else:
            kind, a, b, n = re.fullmatch(r'prop_(layer|extremal)_a(\d+)_b(\d+)_n(\d+)', tag).groups()
            a, b, n = int(a), int(b), int(n)
            T.check('ramsey-lp', n == a + b - 3 and a % 2 == 1 and b % 4 == 0, f'{tag}: n')
            q, capG = (b - 2) // 2, (a - 2) * n // 2
            A = [[1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0]]
            rhs = [capG, q - 1, (n - 1) * q, n * (n - 1) // 2] if kind == 'layer' else [capG - 1, q, (n - 1) * q, n * (n - 1) // 2]
        prob = r['goal']['problem']
        T.check('ramsey-lp', r['goal']['type'] == 'linearProgramInfeasible' and mat(prob['constraints']) == A and
                [int(x) for x in prob['rhs']] == rhs and r['A'] == A and r['b'] == rhs, f'{tag}: LP != counting bound')
        w = r['plan']['proof']['steps'][-1]['witness']
        y = [Fraction(x) for x in w['dual']]
        T.check('ramsey-lp', w['kind'] == 'infeasible' and
                all(sum(y[i] * A[i][j] for i in range(len(A))) >= 0 for j in range(len(A[0]))) and
                sum(y[i] * rhs[i] for i in range(len(rhs))) < 0, f'{tag}: Farkas multiplier')
        check_export('lean-exports', tag, r, EXP / 'ramsey' / tag, 'infeasible')


def ramsey_feasible():
    for p in sorted((RES / 'ramsey' / 'lp_feasible').glob('*.json')):
        r = load(p)
        tag = p.stem
        a, b, N = map(int, re.fullmatch(r'thm15_S(\d+)_M(\d+)_N(\d+)_counting_feasible', tag).groups())
        A, rhs, caps = counting_lp([('S', a), ('M', b)], N)
        T.check('ramsey-feasible', a % 2 == 1 and b % 4 == 0 and N == star_nested_value([a], [b]), f'{tag}: parity case')
        T.check('ramsey-feasible', sum(caps) == N * (N - 1) // 2, f'{tag}: caps do not sum to C(N,2)')
        prob = r['goal']['problem']
        x = [Fraction(v) for v in r['goal']['point']]
        T.check('ramsey-feasible', mat(prob['constraints']) == A and [int(v) for v in prob['rhs']] == rhs and
                all(v >= 0 for v in x) and all(sum(A[i][j] * x[j] for j in range(len(x))) == rhs[i] for i in range(len(A))),
                f'{tag}: feasible point')
        check_export('lean-exports', tag, r, EXP / 'ramsey_feasible' / tag, 'feasible')


def caterpillar(word):  # normal form (1) of arXiv:2611.26896: U moves the left end right, V the right end left
    a = len(word) + 2
    u, v = 0, a - 1
    E = [(u, v)]
    for s in word:
        if s == 'U':
            u += 1
        else:
            v -= 1
        E.append((u, v))
    return a, E


def embeds(E, a, G, n, group):
    """Gamma-embeddability via Lemma 2.3: phi is increasing up to rotation iff, after rotating
    the host so that phi(0) is first, phi is increasing. Dihedral: also the reflected pattern."""
    variants = [E] + ([[(a - 1 - x, a - 1 - y) for x, y in E]] if group == 'dih' else [])
    for F in variants:
        for p0 in range(n):
            for offs in itertools.combinations(range(1, n), a - 1):
                phi = [p0] + [(p0 + d) % n for d in offs]
                if all((min(phi[x], phi[y]), max(phi[x], phi[y])) in G for x, y in F):
                    return True
    return False


def colourings():
    groups = [(CERT / 'p53_certificates.json', 7, 8, 'cyc')]
    for p in sorted(CERT.glob('cert_*.json')):
        d = load(p)
        groups.append((p, d['a'], d['b'], d['group']))
    total = 0
    for p, a, b, group in groups:
        d = load(p)
        for c in d['certificates']:
            if c.get('sat') != 'SAT':
                continue
            total += 1
            rid = f'{p.name}:{c["caterpillar"]}'
            n = a + b - 3
            aa, E = caterpillar(c['caterpillar'])
            T.check('colourings', aa == a and sorted(map(tuple, c['edges'])) == sorted(E) and
                    set(c['caterpillar']) != {'U'} and set(c['caterpillar']) != {'V'}, f'{rid}: caterpillar / non-star')
            red = {tuple(sorted(e)) for e in c['colour0']}
            blue = {tuple(sorted(e)) for e in c['colour1']}
            T.check('colourings', not (red & blue) and red | blue == set(itertools.combinations(range(n), 2)),
                    f'{rid}: not a 2-colouring of K_{n}')
            T.check('colourings', not embeds(E, a, red, n, group), f'{rid}: H embeds in red')
            Mb = [(v, b - 1 - v) for v in range(b // 2)]
            T.check('colourings', not embeds(Mb, b, blue, n, group), f'{rid}: M_{b} embeds in blue')
            N1 = n + 1  # upper bound R <= a+b-2 by counting (Theorem 2.7 + Lemma 4.1)
            T.check('colourings', (a - 2) * N1 // 2 + (b - 2) * N1 // 2 < N1 * (N1 - 1) // 2, f'{rid}: counting')
            # Proposition (necessary condition): extremal, every layer has (b-2)/2 blue edges, sum v deg = 0 mod n
            deg = [0] * n
            for x, y in red:
                deg[x] += 1; deg[y] += 1
            layers = [sum(1 for x, y in blue if (x + y) % n == s) for s in range(n)]
            T.check('colourings', len(red) == (a - 2) * n // 2 and all(L == (b - 2) // 2 for L in layers) and
                    sum(v * deg[v] for v in range(n)) % n == 0 and len(set(deg)) > 1, f'{rid}: Proposition (i)-(iii)')
    T.check('colourings', total == 31, f'expected 31 colourings, found {total}')


def connectivity(graphs):
    d = load(RES / 'connectivity' / 'connectivity_vs_centroid.json')
    for r in d['rows']:
        nv, edges = r['nv'], [tuple(e) for e in r['edges']]
        cert = r['certificate']
        if cert['kind'] == 'connected':
            parent = list(range(nv))
            def find(x):
                while parent[x] != x:
                    x = parent[x]
                return x
            for t in cert['tree']:
                x, y = edges[t]
                parent[find(x)] = find(y)
            ok = len(cert['tree']) == nv - 1 and len({find(v) for v in range(nv)}) == 1
        else:
            S = cert['cut']
            ok = any(S) and not all(S) and all(S[x] == S[y] for x, y in edges)
        T.check('connectivity', ok and r['connected'] == (cert['kind'] == 'connected'), f'{r["graph"]}: certificate')
        T.check('connectivity', (r['cent_ablock_dim_Q'] == 1) == r['connected'] and
                (r['cent_ablock_dim_F2'] == 1) == r['connected'] and
                r['cent_ablock_dim_Q'] == menet_dim('Cent', nv, edges, 0), f'{r["graph"]}: centroid dimension')


def main(argv):
    want = set(argv) or {'lie', 'ramsey', 'colourings', 'connectivity'}
    graphs = None
    if 'lie' in want or 'connectivity' in want:
        graphs = lie_components()
    if 'lie' in want:
        lie_functionals(graphs)
    if 'ramsey' in want:
        ramsey_lp(); ramsey_feasible()
    if 'colourings' in want:
        colourings()
    if 'connectivity' in want:
        connectivity(graphs)
    print(f'{"section":<20}{"passed":>8}{"failed":>8}')
    for s in sorted(set(T.ok) | set(T.bad)):
        print(f'{s:<20}{T.ok.get(s, 0):>8}{len(T.bad.get(s, [])):>8}')
    for s, L in T.bad.items():
        for w in L[:10]:
            print('FAIL', s, w)
    print('ALL CHECKS PASSED' if not T.bad else 'SOME CHECKS FAILED')
    return 1 if T.bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
