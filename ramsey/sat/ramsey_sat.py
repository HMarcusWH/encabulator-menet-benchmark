"""Cyclic / dihedral Ramsey numbers by SAT, straight from the definitions in
Damnjanovic-Furmanov-Maccarello-Menet (arXiv:2611.26896), Section 1-2.

H (vertex set {0..a-1}) is Gamma_cyc-embeddable in G (vertex set {0..n-1}) iff some
rotation rho^t(H) has an increasing copy in G, i.e. there is an a-subset
c_0 < ... < c_{a-1} with {c_x, c_y} in E(G) for every edge {x,y} of rho^t(H).
Gamma_dih additionally allows tau(H) (x -> a-1-x) and its rotations.

A k-colouring of K_n avoids (H_1..H_k) iff no colour class j contains such a copy of H_j.
R(H_1..H_k) = least n for which no avoiding colouring exists.
"""
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def norm(g):
    return frozenset(tuple(sorted(e)) for e in g)


def rotate(edges, a, t):
    return norm(((x + t) % a, (y + t) % a) for x, y in edges)


def reflect(edges, a):
    return norm((a - 1 - x, a - 1 - y) for x, y in edges)


def patterns(edges, a, group):
    """distinct edge-patterns (on positions 0..a-1) whose increasing copies witness embeddability."""
    base = [norm(edges)]
    if group == 'dih':
        base.append(reflect(edges, a))
    out = set()
    for g in base:
        for t in range(a):
            out.add(rotate(g, a, t))
    return sorted(out, key=sorted)


# ------------------------------------------------------------------ graph families
def star(a):
    return a, [(0, j) for j in range(1, a)]


def nested_matching(b):
    assert b % 2 == 0
    return b, [(v, b - 1 - v) for v in range(b // 2)]


def monotone_cycle(a):
    if a == 2:
        return 2, [(0, 1)]
    return a, [(i, i + 1) for i in range(a - 1)] + [(0, a - 1)]


def complete(a):
    return a, list(itertools.combinations(range(a), 2))


def separated_caterpillars(a):
    """all separated caterpillars of order a in the normal form (1) of the paper,
    indexed by a step word in {U, V}^(a-2): U: u+=1, V: v-=1."""
    if a == 1:
        return {'': (1, [])}
    res = {}
    for word in itertools.product('UV', repeat=a - 2):
        u, v = 0, a - 1
        E = [(u, v)]
        for s in word:
            if s == 'U':
                u += 1
            else:
                v -= 1
            E.append((u, v))
        assert v - u == 1 and len(set(E)) == a - 1
        res[''.join(word)] = (a, E)
    return res


def alternating_path(a):
    # (0, a-1, 1, a-2, 2, ...)
    seq = []
    lo, hi = 0, a - 1
    while lo <= hi:
        seq.append(lo); lo += 1
        if lo <= hi + 0 and len(seq) < a:
            seq.append(hi); hi -= 1
    seq = seq[:a]
    return a, [tuple(sorted((seq[i], seq[i + 1]))) for i in range(a - 1)]


# ------------------------------------------------------------------ SAT
def avoiding_colouring(n, graphs, group='cyc', solver_cls=Cadical153, symmetry=True,
                       star_card=True, return_model=False):
    """graphs: list of (a, edges, kind) ; kind 'star' allows a cardinality encoding."""
    pool = IDPool()
    k = len(graphs)
    E = list(itertools.combinations(range(n), 2))
    x = {(e, j): pool.id(('x', e, j)) for e in E for j in range(k)}
    clauses = []
    for e in E:
        clauses.append([x[(e, j)] for j in range(k)])
    for j, (a, edges, kind) in enumerate(graphs):
        if a > n:
            continue
        if kind == 'star' and star_card:
            # S_a embeddable iff some vertex has >= a-1 neighbours in colour j
            for v in range(n):
                lits = [x[(tuple(sorted((v, w))), j)] for w in range(n) if w != v]
                if a - 1 <= len(lits):
                    enc = CardEnc.atmost(lits=lits, bound=a - 2, vpool=pool, encoding=EncType.seqcounter)
                    clauses.extend(enc.clauses)
            continue
        if not edges:
            # K_1 (or edgeless): always embeddable once n >= a -> colour j unusable;
            # an edgeless graph of order a<=n is trivially embeddable, so the colouring fails
            clauses.append([])
            continue
        pats = patterns(edges, a, group)
        for C in itertools.combinations(range(n), a):
            for P in pats:
                clauses.append([-x[((C[p], C[q]), j)] for p, q in P])
    if symmetry and k >= 1:
        pass  # (kept simple: no symmetry breaking, so a SAT answer is a genuine colouring)
    with solver_cls(bootstrap_with=clauses) as s:
        sat = s.solve()
        model = s.get_model() if (sat and return_model) else None
    if return_model and sat:
        mset = set(l for l in model if l > 0)
        col = {}
        for e in E:
            for j in range(k):
                if x[(e, j)] in mset:
                    col[e] = j
                    break
        return True, col
    return sat, None


def check_colouring(n, col, graphs, group='cyc'):
    """independent brute-force check that a colouring avoids every H_j."""
    for j, (a, edges, kind) in enumerate(graphs):
        if a > n:
            continue
        Gj = {e for e, c in col.items() if c == j}
        for P in patterns(edges, a, group):
            for C in itertools.combinations(range(n), a):
                if all((C[p], C[q]) in Gj for p, q in P):
                    return False
    return True


def ramsey(graphs, group='cyc', start=None, stop=60, verbose=False):
    """least n with no avoiding colouring; also returns a verified witness colouring on n-1."""
    n = start if start is not None else max(a for a, _, _ in graphs)
    n = max(n, 1)
    witness = None
    # walk down to make sure 'start' is not already above the answer
    while n > 1:
        sat, col = avoiding_colouring(n - 1, graphs, group, return_model=True)
        if sat:
            witness = (n - 1, col)
            break
        n -= 1
    while n <= stop:
        sat, col = avoiding_colouring(n, graphs, group, return_model=True)
        if verbose:
            print('  n =', n, 'SAT' if sat else 'UNSAT', flush=True)
        if not sat:
            ok = witness is None or check_colouring(witness[0], witness[1], graphs, group)
            return n, ok
        witness = (n, col)
        n += 1
    return None, None


# ------------------------------------------------------------------ time-limited variant
import threading


def solve_tl(n, graphs, group='cyc', timeout=None):
    """returns ('SAT', colouring) / ('UNSAT', None) / ('UNKNOWN', None)."""
    pool = IDPool()
    k = len(graphs)
    E = list(itertools.combinations(range(n), 2))
    x = {(e, j): pool.id(('x', e, j)) for e in E for j in range(k)}
    clauses = [[x[(e, j)] for j in range(k)] for e in E]
    for j, (a, edges, kind) in enumerate(graphs):
        if a > n:
            continue
        if kind == 'star':
            for v in range(n):
                lits = [x[(tuple(sorted((v, w))), j)] for w in range(n) if w != v]
                if a - 1 <= len(lits):
                    clauses.extend(CardEnc.atmost(lits=lits, bound=a - 2, vpool=pool,
                                                  encoding=EncType.seqcounter).clauses)
            continue
        if not edges:
            clauses.append([])
            continue
        for C in itertools.combinations(range(n), a):
            for P in patterns(edges, a, group):
                clauses.append([-x[((C[p], C[q]), j)] for p, q in P])
    # NOTE: pysat's CaDiCaL ignores interrupt(), so the time limit is enforced by running the
    # solver in a forked child process that is killed when the limit is reached.
    if timeout:
        import multiprocessing as mp
        ctx = mp.get_context('fork')
        rd, wr = ctx.Pipe(False)

        def work():
            s_ = Cadical153(bootstrap_with=clauses)
            r_ = s_.solve()
            wr.send((r_, s_.get_model() if r_ else None))
        proc = ctx.Process(target=work)
        proc.start()
        if rd.poll(timeout):
            r, model = rd.recv()
            proc.join()
        else:
            proc.kill(); proc.join()
            return 'UNKNOWN', None
    else:
        s = Cadical153(bootstrap_with=clauses)
        r = s.solve()
        model = s.get_model() if r else None
        s.delete()
    col = None
    if r:
        m = set(l for l in model if l > 0)
        col = {}
        for e in E:
            for j in range(k):
                if x[(e, j)] in m:
                    col[e] = j
                    break
    return ('SAT' if r else 'UNSAT'), col


def ramsey_window(graphs, lo, hi, group='cyc', timeout=None):
    """Decide R within [lo, hi]: returns dict n -> status, with verified witnesses for SAT."""
    out = {}
    for n in range(lo, hi + 1):
        st, col = solve_tl(n, graphs, group, timeout)
        if st == 'SAT':
            st = 'SAT-verified' if check_colouring(n, col, graphs, group) else 'SAT-CHECK-FAILED'
        out[n] = (st, col)
        if st == 'UNSAT':
            break
    return out
