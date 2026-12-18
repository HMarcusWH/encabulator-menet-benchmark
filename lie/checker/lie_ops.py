"""Independent brute-force computation of operator spaces of Dani-Mainkar graph Lie algebras.

Written from the definitions only (not from Menet's script or his parameterisations).
Every space is the solution set of the defining identity evaluated on basis elements;
existential witnesses (QDer, GDer) are handled by projection:
    dim proj_D(S) = nullity(S) - nullity(S with all D-variables forced to zero).

Fields: Q (exact Fractions) or F_p.
"""
from fractions import Fraction
import itertools


# ---------------------------------------------------------------- linear algebra
class Elim:
    """Incremental sparse Gaussian elimination over Q (p=0) or F_p."""

    def __init__(self, p):
        self.p = p
        self.piv = {}  # pivot column -> normalised row (dict)

    def _norm(self, v):
        if self.p:
            return v % self.p
        return v

    def add(self, row):
        p = self.p
        if p:
            cur = {k: v % p for k, v in row.items() if v % p}
        else:
            cur = {k: Fraction(v) for k, v in row.items() if v}
        while cur:
            col = min(cur)
            if col in self.piv:
                f = cur[col]
                for c, v in self.piv[col].items():
                    nv = cur.get(c, 0) - f * v
                    if p:
                        nv %= p
                    if nv:
                        cur[c] = nv
                    else:
                        cur.pop(c, None)
            else:
                lead = cur[col]
                if p:
                    inv = pow(lead, p - 2, p)
                    self.piv[col] = {c: (v * inv) % p for c, v in cur.items()}
                else:
                    self.piv[col] = {c: v / lead for c, v in cur.items()}
                return True
        return False

    def rank(self):
        return len(self.piv)


def nullity(rows, nvars, p, forced_zero=()):
    e = Elim(p)
    for r in rows:
        e.add(r)
    for v in forced_zero:
        e.add({v: 1})
    return nvars - e.rank()


# ---------------------------------------------------------------- graph Lie algebra
class GraphLie:
    def __init__(self, n, edges):
        self.n = n
        self.edges = sorted(tuple(sorted(e)) for e in edges)
        self.m = len(self.edges)
        self.dim = n + self.m
        self.eidx = {e: n + i for i, e in enumerate(self.edges)}
        self.N = [set() for _ in range(n)]
        for u, v in self.edges:
            self.N[u].add(v)
            self.N[v].add(u)
        # br[i][j] = list of (k, c): [b_i, b_j] = sum c * b_k
        d = self.dim
        self.br = [[[] for _ in range(d)] for _ in range(d)]
        for (u, v), k in self.eidx.items():
            self.br[u][v] = [(k, 1)]
            self.br[v][u] = [(k, -1)]

    # invariants used by the paper's formulas
    def vic(self, w, u):
        return self.N[w] <= (self.N[u] | {u})

    def invariants(self):
        n = self.n
        U = [sum(1 for u in range(n) if self.vic(w, u)) for w in range(n)]
        iso = sum(1 for u in range(n) if not self.N[u])
        seen, c2 = set(), 0
        for u in range(n):
            if self.N[u] and u not in seen:
                c2 += 1
                st = [u]
                while st:
                    x = st.pop()
                    if x not in seen:
                        seen.add(x)
                        st.extend(self.N[x])
        leaves = sum(1 for u in range(n) if len(self.N[u]) == 1)
        antichain = all(not self.vic(w, u) for w in range(n) for u in range(n) if w != u)
        return dict(U=U, vic=sum(U), iso=iso, c2=c2, leaves=leaves, antichain=antichain)


def _addto(row, var, c):
    row[var] = row.get(var, 0) + c


def lin_var(off, d, r, c):
    """variable for coefficient of b_r in X(b_c), X stored at offset off."""
    return off + r * d + c


def eq_rows_generic(L, i, j, terms):
    """Build rows for the identity  sum_terms = 0  evaluated at basis pair (i, j).

    terms: list of (kind, off, sign) where kind in
       'X[ij]'  -> X([b_i, b_j])
       '[Xi,j]' -> [X b_i, b_j]
       '[i,Xj]' -> [b_i, X b_j]
    returns dict output-index -> row
    """
    d = L.dim
    rows = {}
    for kind, off, s in terms:
        if kind == 'X[ij]':
            for k, c in L.br[i][j]:
                for out in range(d):
                    _addto(rows.setdefault(out, {}), lin_var(off, d, out, k), s * c)
        elif kind == '[Xi,j]':
            for r in range(d):
                for k, c in L.br[r][j]:
                    _addto(rows.setdefault(k, {}), lin_var(off, d, r, i), s * c)
        elif kind == '[i,Xj]':
            for r in range(d):
                for k, c in L.br[i][r]:
                    _addto(rows.setdefault(k, {}), lin_var(off, d, r, j), s * c)
    return [{v: c for v, c in r.items() if c} for r in rows.values()]


def space_dims(L, p, which=('Der', 'QDer', 'GDer', 'Cent', 'QCent', 'Comm')):
    d = L.dim
    D2 = d * d
    pairs = [(i, j) for i in range(d) for j in range(d)]
    out = {}
    if 'Der' in which:
        rows = []
        for i, j in pairs:
            rows += eq_rows_generic(L, i, j, [('X[ij]', 0, 1), ('[Xi,j]', 0, -1), ('[i,Xj]', 0, -1)])
        out['Der'] = nullity(rows, D2, p)
    if 'QDer' in which:  # D at 0, D' at D2
        rows = []
        for i, j in pairs:
            rows += eq_rows_generic(L, i, j, [('X[ij]', D2, 1), ('[Xi,j]', 0, -1), ('[i,Xj]', 0, -1)])
        out['QDer'] = nullity(rows, 2 * D2, p) - nullity(rows, 2 * D2, p, forced_zero=range(D2))
    if 'GDer' in which:  # D at 0, D' at D2, D'' at 2*D2
        rows = []
        for i, j in pairs:
            rows += eq_rows_generic(L, i, j, [('X[ij]', 2 * D2, 1), ('[Xi,j]', 0, -1), ('[i,Xj]', D2, -1)])
        out['GDer'] = nullity(rows, 3 * D2, p) - nullity(rows, 3 * D2, p, forced_zero=range(D2))
    if 'Cent' in which:
        rows = []
        for i, j in pairs:
            rows += eq_rows_generic(L, i, j, [('X[ij]', 0, 1), ('[Xi,j]', 0, -1)])
            rows += eq_rows_generic(L, i, j, [('X[ij]', 0, 1), ('[i,Xj]', 0, -1)])
        out['Cent'] = nullity(rows, D2, p)
    if 'QCent' in which:
        rows = []
        for i, j in pairs:
            rows += eq_rows_generic(L, i, j, [('[Xi,j]', 0, 1), ('[i,Xj]', 0, -1)])
        out['QCent'] = nullity(rows, D2, p)
    if 'Comm' in which:
        # [psi(x), x] = 0 for all x: the quadratic form must vanish identically.
        # Coefficient of x_i^2: [psi b_i, b_i]; of x_i x_j (i<j): [psi b_i, b_j] + [psi b_j, b_i].
        # Over F_2 the multilinear reduction gives the same coefficient conditions.
        rows = []
        for i in range(d):
            rows += eq_rows_generic(L, i, i, [('[Xi,j]', 0, 1)])
            for j in range(i + 1, d):
                acc = {}
                for i0, j0 in ((i, j), (j, i)):
                    for r in range(d):
                        for k, c in L.br[r][j0]:
                            _addto(acc.setdefault(k, {}), lin_var(0, d, r, i0), c)
                rows += [{v: c for v, c in r.items() if c} for r in acc.values()]
        out['Comm'] = nullity(rows, D2, p)
    return out


def bider_dims(L, p, variants=('all', 'sym', 'skew', 'alt'), image_in_E=False):
    """Biderivations: delta(b_i, b_j) = sum_k T[k,i,j] b_k  (d^3 unknowns)."""
    d = L.dim
    nv = d ** 3

    def var(k, i, j):
        return (k * d + i) * d + j

    rows = []
    # slot 1: delta([a,b], y) = [delta(a,y), b] + [a, delta(b,y)]
    for a in range(d):
        for b in range(d):
            for y in range(d):
                acc = {}
                for k, c in L.br[a][b]:
                    for out in range(d):
                        _addto(acc.setdefault(out, {}), var(out, k, y), c)
                for r in range(d):
                    for k, c in L.br[r][b]:
                        _addto(acc.setdefault(k, {}), var(r, a, y), -c)
                    for k, c in L.br[a][r]:
                        _addto(acc.setdefault(k, {}), var(r, b, y), -c)
                rows += [{v: c for v, c in r.items() if c} for r in acc.values()]
    # slot 2: delta(x, [a,b]) = [delta(x,a), b] + [a, delta(x,b)]
    for x in range(d):
        for a in range(d):
            for b in range(d):
                acc = {}
                for k, c in L.br[a][b]:
                    for out in range(d):
                        _addto(acc.setdefault(out, {}), var(out, x, k), c)
                for r in range(d):
                    for k, c in L.br[r][b]:
                        _addto(acc.setdefault(k, {}), var(r, x, a), -c)
                    for k, c in L.br[a][r]:
                        _addto(acc.setdefault(k, {}), var(r, x, b), -c)
                rows += [{v: c for v, c in r.items() if c} for r in acc.values()]
    out = {}
    imgE = [var(k, i, j) for k in range(L.n) for i in range(d) for j in range(d)]
    for vnt in variants:
        extra = []
        if vnt in ('sym', 'skew', 'alt'):
            sgn = -1 if vnt == 'sym' else 1
            for k in range(d):
                for i in range(d):
                    for j in range(i + 1, d):
                        extra.append({var(k, i, j): 1, var(k, j, i): sgn})
                    if vnt == 'alt':
                        extra.append({var(k, i, i): 1})
                    elif vnt == 'skew':
                        extra.append({var(k, i, i): 2})   # delta(b_i,b_i) = -delta(b_i,b_i)
        out[vnt] = nullity(rows + extra, nv, p)
        if image_in_E:
            out[vnt + '_inE'] = nullity(rows + extra, nv, p, forced_zero=imgE)
    return out


# ---------------------------------------------------------------- predictions
def predictions(L, p):
    I = L.invariants()
    n, m = L.n, L.m
    U, vic, iso, c2, leaves = I['U'], I['vic'], I['iso'], I['c2'], I['leaves']
    char2 = (p == 2)
    C2 = lambda x: x * (x - 1) // 2
    comm = c2 + iso * (n + m) + n * m + m * m
    pred = {
        'Der': vic + n * m,
        'QDer': vic + n * m + m * m + iso * m,
        'GDer': vic + n * m + m * m + iso * m,      # paper: char != 2; conjectured here for all chars
        'Cent': c2 + iso * n + n * m,
        'Comm': comm,
        'QCent': comm + (leaves if char2 else 0),   # char 2: extra freedom from degree-1 vertices
        'bider_all': sum(u * u for u in U) + n * n * m,
        'bider_sym': sum(C2(u + 1) for u in U) + C2(n + 1) * m,
        'bider_skew': (sum(C2(u + 1) for u in U) + C2(n + 1) * m) if char2 else (sum(C2(u) for u in U) + C2(n) * m),
        'bider_alt': sum(C2(u) for u in U) + C2(n) * m,
    }
    return pred, I
