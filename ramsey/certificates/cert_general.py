"""Certificates for Problem 5.3 exceptions: R_G(H, M_b) = a+b-2 > a+b-3 = R_G(S_a, M_b)
(a odd, b = 0 mod 4, G in {cyc, dih}).

lower bound: explicit 2-colouring of K_{a+b-3}, re-checked by two checkers independent of the
SAT encoder: (A) literal definition (backtracking over injective homomorphisms, then 'increasing
up to a cyclic shift' tested directly; dihedral = also the reflected H), with sound pruning by
counting linear descents; (B) Lemma 2.3 characterisation.
upper bound a+b-2: the paper's counting argument (Thm 2.7 + Lemma 4.1) at n = a+b-2.
usage: cert_general.py a b group word [word ...]
"""
import sys, json, itertools
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import separated_caterpillars, nested_matching, solve_tl
from cert_p53 import cyc_increasing, embeds_lemma23, counting_upper_bound


def embeds_literal(Hedges, a, Gset, n, group):
    variants = [Hedges]
    if group == 'dih':
        variants.append([(a - 1 - x, a - 1 - y) for x, y in Hedges])
    for E in variants:
        adj = {x: set() for x in range(a)}
        for x, y in E:
            adj[x].add(y); adj[y].add(x)
        phi = [None] * a
        used = set()

        def bt(i, desc):
            if i == a:
                return cyc_increasing(phi)
            for v in range(n):
                if v in used:
                    continue
                d = desc + (1 if i > 0 and phi[i - 1] > v else 0)
                if d > 1:  # a cyclically increasing sequence has exactly one cyclic descent
                    continue
                if any(phi[y] is not None and (min(v, phi[y]), max(v, phi[y])) not in Gset for y in adj[i]):
                    continue
                phi[i] = v; used.add(v)
                if bt(i + 1, d):
                    return True
                phi[i] = None; used.discard(v)
            return False
        if bt(0, 0):
            return True
    return False


if __name__ == '__main__':
    a, b, group = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    words = sys.argv[4:]
    n = a + b - 3
    bE = nested_matching(b)[1]
    cats = separated_caterpillars(a)
    out = {'a': a, 'b': b, 'group': group, 'n': n,
           'upper_bound_a+b-2_by_counting': counting_upper_bound(a, b, n + 1), 'certificates': []}
    for w in words:
        E = cats[w][1]
        st, col = solve_tl(n, [(a, E, 'cat'), (b, bE, 'nest')], group, 3600)
        entry = {'caterpillar': w, 'edges': E, 'sat': st}
        if st == 'SAT':
            G0 = {e for e, c in col.items() if c == 0}
            G1 = {e for e, c in col.items() if c == 1}
            chk = [embeds_literal(E, a, G0, n, group), embeds_lemma23(E, a, G0, n, group),
                   embeds_literal(bE, b, G1, n, group), embeds_lemma23(bE, b, G1, n, group)]
            entry.update(colour0=sorted(G0), colour1=sorted(G1), checks=chk,
                         certified=not any(chk), sizes=[len(G0), len(G1)])
        out['certificates'].append(entry)
        print(group, a, b, w, st, entry.get('certified'), entry.get('sizes'), flush=True)
    print('counting proves R <=', n + 1, ':', out['upper_bound_a+b-2_by_counting'])
    json.dump(out, open(f'{ROOT}/ramsey/certificates/cert_{group}_{a}_{b}.json', 'w'))
