"""Certificate for: R_cyc(H, M_8^nest) = 13 > 12 = R_cyc(S_7, M_8^nest) for some separated
caterpillars H of order 7 (arXiv:2611.26896, Problem 5.3).

* lower bound: an explicit 2-colouring of K_12, checked by two checkers that share no code with
  the SAT encoder: (A) literal definition, backtracking over all injective homomorphisms and then
  testing 'increasing up to a cyclic shift' directly; (B) the characterisation of Lemma 2.3.
* upper bound 13: the paper's own counting (Thm 2.7 + Lemma 4.1), recomputed here.
"""
import sys, json, itertools
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import separated_caterpillars, nested_matching, solve_tl, patterns

OUT = f'{ROOT}/ramsey/certificates/p53_certificates.json'


def cyc_increasing(phi):
    a = len(phi)
    return any(all(phi[(t + i) % a] < phi[(t + i + 1) % a] for i in range(a - 1)) for t in range(a))


def embeds_literal(Hedges, a, Gset, n, group):
    """checker A: backtracking over injective homomorphisms V(H) -> [n], literal definition.
    group 'dih': also allow H composed with the reflection x -> a-1-x."""
    variants = [Hedges]
    if group == 'dih':
        variants.append([(a - 1 - x, a - 1 - y) for x, y in Hedges])
    for E in variants:
        adj = {x: set() for x in range(a)}
        for x, y in E:
            adj[x].add(y); adj[y].add(x)
        order = list(range(a))
        phi = [None] * a
        used = set()

        def bt(i):
            if i == a:
                return cyc_increasing(phi)
            x = order[i]
            for v in range(n):
                if v in used:
                    continue
                ok = True
                for y in adj[x]:
                    if phi[y] is not None and (min(v, phi[y]), max(v, phi[y])) not in Gset:
                        ok = False
                        break
                if not ok:
                    continue
                phi[x] = v; used.add(v)
                if bt(i + 1):
                    return True
                phi[x] = None; used.discard(v)
            return False
        if bt(0):
            return True
    return False


def embeds_lemma23(Hedges, a, Gset, n, group):
    """checker B: phi increasing up to cyclic shift iff x -> (phi(x)-phi(0)) mod n is increasing."""
    variants = [Hedges]
    if group == 'dih':
        variants.append([(a - 1 - x, a - 1 - y) for x, y in Hedges])
    for E in variants:
        for p0 in range(n):
            for offs in itertools.combinations(range(1, n), a - 1):
                phi = [p0] + [(p0 + d) % n for d in offs]
                if all((min(phi[x], phi[y]), max(phi[x], phi[y])) in Gset for x, y in E):
                    return True
    return False


def counting_upper_bound(a, b, n):
    # Thm 2.7: caterpillar-free => |E| <= floor((a-2)n/2); Lemma 4.1: M_b-free => |E| <= (b-2)n/2
    return (a - 2) * n // 2 + (b - 2) * n // 2 < n * (n - 1) // 2


if __name__ == '__main__':
    a, b, n = 7, 8, 12
    bE = nested_matching(b)[1]
    cats = separated_caterpillars(a)
    certs = []
    # rotation classes
    seen = {}
    for w, (aa, E) in cats.items():
        key = frozenset(patterns(E, a, 'cyc'))
        seen.setdefault(key, w)
    reps = sorted(seen.values())
    print('order-7 separated caterpillars:', len(cats), 'cyclic rotation classes:', len(reps))
    for w in reps:
        E = cats[w][1]
        st, col = solve_tl(n, [(a, E, 'cat'), (b, bE, 'nest')], 'cyc', 600)
        entry = {'caterpillar': w, 'edges': E, 'n': n, 'sat': st}
        if st == 'SAT':
            G0 = {e for e, c in col.items() if c == 0}
            G1 = {e for e, c in col.items() if c == 1}
            A0 = embeds_literal(E, a, G0, n, 'cyc'); B0 = embeds_lemma23(E, a, G0, n, 'cyc')
            A1 = embeds_literal(bE, b, G1, n, 'cyc'); B1 = embeds_lemma23(bE, b, G1, n, 'cyc')
            entry.update(colour0=sorted(G0), colour1=sorted(G1),
                         H_in_colour0=[A0, B0], M8_in_colour1=[A1, B1],
                         certified_lower_bound_13=(not A0 and not B0 and not A1 and not B1),
                         sizes=[len(G0), len(G1)])
        certs.append(entry)
        print(w, st, entry.get('certified_lower_bound_13'), entry.get('sizes'), flush=True)
    ub = counting_upper_bound(a, b, 13)
    print('counting bound proves R <= 13 for every order-7 caterpillar vs M_8:', ub)
    json.dump({'upper_bound_13_by_counting': ub, 'certificates': certs}, open(OUT, 'w'))
