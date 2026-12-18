"""Theorem (connectivity <=> small centroid), instance check: for every graph with |V| >= 2, no isolated vertices
and |V| <= 5, the Encabulator builds and verifies a spanning-tree or separating-cut certificate; the Cent A-block
dimension (from the drill's Smith/rank data) must be 1 exactly for the connected ones."""
import sys, json
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc
from lie_systems import graphs_upto, invariants
OUT = f'{ROOT}/encabulator/results/connectivity'
summ = {g['graph']: g for g in json.load(open(f'{ROOT}/encabulator/results/lie/summary.json'))['graphs']}
E = Enc(); rows = []
for name, nv, edges in graphs_upto(5):
    I = invariants(nv, edges)
    if nv < 2 or I['iso']:
        continue
    graph = {'vertices': nv, 'edges': [list(e) for e in edges]}
    c = E.call('domain_call', {'domain': 'graph-construction', 'operation': 'constructUndirectedConnectivity', 'args': [graph]})
    w = c['result']['result']
    w = w.get('witness', w)
    v = E.call('domain_call', {'domain': 'finite', 'operation': 'verifyUndirectedConnectivity', 'args': [graph, w]})
    cent = summ[name]['ops']['Cent']
    rows.append({'graph': name, 'nv': nv, 'edges': edges, 'certificate': w, 'verified': v['result']['result'],
                 'connected': w.get('kind') == 'connected', 'cent_ablock_dim_Q': cent['dims_from_smith']['Q'],
                 'cent_ablock_dim_F2': cent['dims_from_smith']['F2'], 'cent_torsion': cent['smith_torsion']})
ok = all(r['verified'] is True and (r['connected'] == (r['cent_ablock_dim_Q'] == 1)) and r['cent_ablock_dim_F2'] == r['cent_ablock_dim_Q'] for r in rows)
json.dump({'all_consistent': ok, 'rows': rows}, open(OUT + '/connectivity_vs_centroid.json', 'w'), indent=1)
print('graphs', len(rows), 'connected', sum(r['connected'] for r in rows), 'all consistent:', ok)
E.close()
