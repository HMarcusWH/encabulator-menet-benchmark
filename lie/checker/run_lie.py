import sys, time, json
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
import networkx as nx
from lie_ops import GraphLie, space_dims, bider_dims, predictions

maxn = int(sys.argv[1]); primes = [int(x) for x in sys.argv[2].split(',')]
maxn_bider = int(sys.argv[3]) if len(sys.argv) > 3 else 0
atlas = [g for g in nx.graph_atlas_g() if 1 <= g.number_of_nodes() <= maxn]
print('graphs:', len(atlas), flush=True)
mism = []
records = []
t0 = time.time()
for p in primes:
    tp = time.time(); cnt = 0
    for g in atlas:
        L = GraphLie(g.number_of_nodes(), list(g.edges()))
        pred, I = predictions(L, p)
        got = space_dims(L, p)
        rec = {'p': p, 'n': L.n, 'edges': L.edges, **{k: got[k] for k in got}}
        for k, v in got.items():
            if v != pred[k]:
                mism.append((p, L.n, L.edges, k, v, pred[k]))
        if L.n <= maxn_bider:
            b = bider_dims(L, p, image_in_E=True)
            for k in ('all', 'sym', 'skew', 'alt'):
                rec['bider_' + k] = b[k]
                if b[k] != pred['bider_' + k]:
                    mism.append((p, L.n, L.edges, 'bider_' + k, b[k], pred['bider_' + k]))
            # Thm 4.3 analogue: skew (char != 2) / alternating (all chars) biderivations land in E iff antichain
            key = 'alt'
            inE_all = (b[key + '_inE'] == b[key])
            if inE_all != I['antichain']:
                mism.append((p, L.n, L.edges, 'alt-rigidity', inE_all, I['antichain']))
            if p != 2:
                inE_skew = (b['skew_inE'] == b['skew'])
                if inE_skew != I['antichain']:
                    mism.append((p, L.n, L.edges, 'skew-rigidity', inE_skew, I['antichain']))
            else:
                rec['skew_rigidity_char2'] = (b['skew_inE'] == b['skew'], I['antichain'])
        records.append(rec); cnt += 1
    print(f'p={p}: {cnt} graphs done in {time.time()-tp:.1f}s, mismatches so far {len(mism)}', flush=True)
print('MISMATCHES:', len(mism))
for x in mism[:40]: print(x)
json.dump({'records': records, 'mismatches': mism}, open(f'{ROOT}/lie/results/lie_ops_n{maxn}_p{"-".join(map(str,primes))}.json', 'w'))
