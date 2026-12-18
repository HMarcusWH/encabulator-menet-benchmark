import json, glob, os, collections
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
B = f'{ROOT}/encabulator/results'
S = json.load(open(B + '/lie/summary.json'))
out = {}
mism = []; tors = collections.Counter(); tors_graphs = collections.defaultdict(list)
nf = est = cf = ncf = cex_ok = 0; basis_ok = basis_n = 0; nonfree = []
for g in S['graphs']:
    for op, o in g['ops'].items():
        if o['dims_from_smith'] != o['dims_independent'] or o['dims_from_smith'] != o['dims_menet'] or not o['all_recheck_ok']:
            mism.append((g['graph'], op, o['dims_from_smith'], o['dims_independent'], o['dims_menet'], o['all_recheck_ok']))
        if o['smith_torsion']:
            tors[(op, tuple(o['smith_torsion']))] += 1
            tors_graphs[op].append((g['graph'], len(g['leaves']), o['smith_torsion']))
        for f in o.get('functionals', []):
            nf += 1; est += f['established']
            if f['char_free']:
                cf += 1
            else:
                ncf += 1; nonfree.append((g['graph'], op, f['claim'], f['obstruction_index'], f['char_p_counterexample']))
                cex_ok += all(f['char_p_counterexample'].values()) and bool(f['char_p_counterexample'])
        for b in o.get('basis', []):
            if 'recheck' in b:
                basis_n += 1; basis_ok += bool(b['recheck']) and b['encabulator'].get('verified') is True
out['graphs'] = len(S['graphs']); out['calls'] = S['calls']
out['dimension_mismatches'] = mism
out['torsion_patterns'] = {f'{k[0]} {list(k[1])}': v for k, v in tors.items()}
# torsion count equals number of leaves?
out['qcent_torsion_equals_leaves'] = all(len(t) == nl and set(t) <= {2} for op, L in tors_graphs.items() for (gname, nl, t) in L if op == 'QCent') \
    and all(len(g['leaves']) == len(g['ops']['QCent']['smith_torsion']) for g in S['graphs'])
out['torsion_ops'] = sorted(tors_graphs)
out['functionals'] = {'total': nf, 'established': est, 'char_free': cf, 'not_char_free': ncf, 'char_p_counterexamples_rechecked': cex_ok}
out['non_char_free_claims_sample'] = nonfree[:6]
out['non_char_free_all_leaf_entries'] = all('not isolated' in c for (_, op, c, d, _) in nonfree) and all(d == 2 for (*_, d, _) in nonfree) and all(op == 'QCent' for (_, op, *__) in nonfree)
out['basis'] = {'checked': basis_n, 'ok': basis_ok}
# Lean builds: one directory per exported pair, with compile.json and the #print axioms log
EXP = f'{ROOT}/encabulator/lean/exports'
for name in ('lie', 'ramsey', 'ramsey_feasible'):
    cj = sorted(glob.glob(f'{EXP}/{name}/*/compile.json'))
    if cj:
        recs = [json.load(open(f)) for f in cj]
        ok = sum(1 for r in recs if r['expected_rc'] == 0 and r['consumer_rc'] == 0)
        ax = collections.Counter()
        for f in glob.glob(f'{EXP}/{name}/*/consumer.log'):
            for line in open(f):
                if 'EncabulatorConsumer.checked' in line:
                    ax[line.split('axioms:')[1].strip()] += 1
        secs = [r['seconds'] for r in recs]
        out['lean_exports_' + name] = {'compiled': len(recs), 'ok': ok, 'axioms': dict(ax), 'mean_seconds': round(sum(secs) / max(1, len(secs)), 1)}
p = f'{B}/connectivity/connectivity_vs_centroid.json'
if os.path.exists(p):
    c = json.load(open(p)); out['connectivity'] = {'graphs': len(c['rows']), 'connected': sum(r['connected'] for r in c['rows']), 'all_consistent': c['all_consistent']}
print(json.dumps(out, indent=1))
json.dump(out, open(B + '/drill_analysis.json', 'w'), indent=1)
