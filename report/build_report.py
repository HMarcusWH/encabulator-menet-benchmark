"""Render REPORT.md to a single self-contained HTML page (report.html). Needs the `markdown` package."""
import re, math, html, markdown
from pathlib import Path

D = Path(__file__).resolve().parent
md = open(f'{D}/REPORT.md', encoding='utf-8').read()
title = md.splitlines()[0].lstrip('# ').strip()
body_md = '\n'.join((' ' * (2 * (len(x) - len(x.lstrip(' ')))) + x.lstrip(' ')) for x in md.splitlines()[1:])
body = markdown.markdown(body_md, extensions=['tables', 'sane_lists'])
body = body.replace('<table>', '<div class="scroll"><table>').replace('</table>', '</table></div>')


def slug(s):
    return re.sub(r'[^a-z0-9]+', '-', re.sub('<[^>]+>', '', s).lower()).strip('-')[:40]


heads = []
def addid(m):
    h = m.group(1)
    sid = slug(h)
    heads.append((sid, re.sub('<[^>]+>', '', h)))
    return f'<h2 id="{sid}">{h}</h2>'
body = re.sub(r'<h2>(.*?)</h2>', addid, body)
short = ['Summary', 'Lie-algebra paper', 'Ramsey paper', 'Encabulator drill', 'Files', 'Encabulator verdict', 'Next steps']
nav = ''.join(f'<a href="#{i}">{short[k] if k < len(short) else html.escape(t)}</a>' for k, (i, t) in enumerate(heads))

# ---- chart data (drawn by script at the svg's own width) ---------------------------
chi = lambda n: n - (math.isqrt(8 * n + 1) - 1) // 2
def fj(l):
    n = 1
    while chi(n) <= l:
        n += 1
    return n
import json as _j
chart_data = _j.dumps({'fj': [fj(l) for l in range(1, 11)], 'sat': [4, 5, 7, 8, 9, 11, 12, 13],
                       'enc': [[6, 11], [7, 40 / 3], [8, 47 / 3], [9, 167 / 9], [10, 200 / 9]]})
svg = '<svg id="chart" role="img" aria-label="Ramsey number of l nested 4-matchings: SAT values on the FJVW staircase; the Encabulator recurrence fit diverges"></svg>'
script = """<script>{
const D=%s, svg=document.getElementById('chart');
function draw(){
  const W=svg.clientWidth||600, small=W<520, H=Math.round(W*(small?0.78:0.56)), ml=small?34:46, mr=small?96:150, mt=14, mb=44;
  svg.setAttribute('viewBox','0 0 '+W+' '+H); svg.setAttribute('height',H);
  const X=l=>ml+(l-1)/9*(W-ml-mr), Y=r=>mt+(24-r)/21*(H-mt-mb), o=[];
  for(let r=3;r<=24;r+=3) o.push('<line x1="'+ml+'" x2="'+(W-mr)+'" y1="'+Y(r)+'" y2="'+Y(r)+'" class="grid"/><text x="'+(ml-7)+'" y="'+(Y(r)+4)+'" class="tick" text-anchor="end">'+r+'</text>');
  for(let l=1;l<=10;l++) o.push('<text x="'+X(l)+'" y="'+(H-mb+19)+'" class="tick" text-anchor="middle">'+l+'</text>');
  o.push('<text x="'+((ml+W-mr)/2)+'" y="'+(H-5)+'" class="axis" text-anchor="middle">number of colours \u2113</text>');
  const pl=(pts,c)=>'<polyline class="'+c+'" points="'+pts.map(([l,r])=>X(l)+','+Y(r)).join(' ')+'"/>';
  o.push(pl([[1,3],[10,21]],'base'));
  o.push(pl(D.fj.map((r,i)=>[i+1,r]),'fj'));
  o.push(pl(D.enc,'enc'));
  D.enc.slice(1).forEach(([l,r])=>o.push('<circle cx="'+X(l)+'" cy="'+Y(r)+'" r="5" class="encdot"/>'));
  D.sat.forEach((r,i)=>o.push('<circle cx="'+X(i+1)+'" cy="'+Y(r)+'" r="6.5" class="sat"><title>\u2113='+(i+1)+': R='+r+'</title></circle>'));
  const t=(x,y,s,c)=>o.push('<text x="'+x+'" y="'+y+'" class="lab '+(c||'')+'">'+s+'</text>');
  t(X(10)+8,Y(22.2)-8,'Encabulator fit');
  t(X(10)+8,Y(21)+14,'2\u2113+1 (base+1)');
  t(X(10)+8,Y(D.fj[9])+5,'FJVW formula','strong');
  o.push('<text x="'+(X(7)-9)+'" y="'+(Y(40/3)-6)+'" class="lab small" text-anchor="end">40/3</text>');
  t(X(3.4),Y(4.6),'SAT-exact values');
  svg.innerHTML=o.join('');
}
const ro=new ResizeObserver(draw); ro.observe(svg); draw();
}</script>""" % chart_data

page = f'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{html.escape(title)}</title>
<meta name="claude:search" content="A research report that reproduces two arXiv papers by Julien Menet and coauthors (graph Lie algebras; cyclic and dihedral Ramsey numbers) with Lean, exact computation, SAT search and the Riemann Encabulator MCP tools. It lists verified results, certified counterexamples, new partial theorems and an honest capability assessment, with tables and one chart.">
<link rel="preconnect" href="https://fonts.googleapis.com"><link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Hanken+Grotesk:wght@300;400;500;700&display=swap" rel="stylesheet">
<style>
:root{{color-scheme:light dark;--bg:light-dark(#ffffff,#1a1a19);--ink:light-dark(#111111,#ededea);--mute:light-dark(#55554f,#a8a8a2);--plane:light-dark(#d8d8d4,#2a2a28);--line:light-dark(#c4c4bf,#3c3c39);--hi:#ffe600}}
:root[data-theme=light]{{color-scheme:light}}:root[data-theme=dark]{{color-scheme:dark}}
*{{box-sizing:border-box;min-width:0}}
body{{margin:0;background:var(--bg);color:var(--ink);font:16.5px/1.6 "Hanken Grotesk",system-ui,sans-serif;overflow-x:clip}}
pre,.scroll{{overflow-x:auto}}.scroll a{{flex:none}}code{{overflow-wrap:anywhere;font-size:.92em}}html{{scroll-padding-top:72px}}
header{{background:var(--plane)}}
.wrap{{max-width:1240px;margin:0 auto;padding:0 clamp(16px,4vw,40px)}}
header .wrap{{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:32px;padding-block:40px 36px;align-items:center}}
@media(max-width:900px){{header .wrap{{grid-template-columns:minmax(0,1fr)}}}}
h1{{font-weight:500;font-size:clamp(30px,3.6vw,44px);line-height:1.05;margin:0 0 18px}}
.lede{{font-size:17px;max-width:62ch}}
.lede b{{font-weight:700}}
figure{{margin:0}}figcaption{{font-size:13.5px;color:var(--mute);margin-top:6px}}
svg{{width:100%;display:block}}
.grid{{stroke:var(--line);stroke-width:1}}.tick{{fill:var(--mute);font-size:13px}}.axis{{fill:var(--ink);font-size:13.5px}}
.base{{fill:none;stroke:var(--mute);stroke-width:1.5;stroke-dasharray:5 5}}
.fj{{fill:none;stroke:var(--ink);stroke-width:2.5}}
.enc{{fill:none;stroke:var(--mute);stroke-width:1.5}}.encdot{{fill:var(--bg);stroke:var(--mute);stroke-width:2}}
.sat{{fill:var(--hi);stroke:#111;stroke-width:2}}
.lab{{fill:var(--ink);font-size:13.5px}}.lab.strong{{font-weight:700}}.lab.small{{fill:var(--mute)}}
nav{{position:sticky;top:0;background:var(--bg);border-bottom:1px solid var(--line);z-index:2}}
nav .wrap{{display:flex;gap:22px;overflow-x:auto;padding-block:12px;white-space:nowrap}}
nav a{{flex:none;color:var(--ink);text-decoration:none;font-size:14.5px}}nav a:hover{{text-decoration:underline}}
@media(max-width:900px){{nav{{position:static}}}}
main .wrap{{padding-block:24px 64px}}
main .wrap > *{{max-width:900px}}
main .wrap > .scroll{{max-width:1100px}}
h2{{font-weight:500;font-size:clamp(24px,2.6vw,32px);line-height:1.15;margin:56px 0 12px;padding-top:18px;border-top:2px solid var(--ink)}}
h3{{font-weight:700;font-size:18px;margin:32px 0 8px}}
a{{color:inherit}}
table{{border-collapse:collapse;margin:14px 0 20px;font-size:15px;min-width:min(100%,560px)}}
th,td{{border-bottom:1px solid var(--line);padding:7px 12px 7px 0;text-align:left;vertical-align:top}}
th{{font-weight:700;border-bottom:2px solid var(--ink)}}
hr{{border:0;margin:0}}
li{{margin:4px 0}}
@media(max-width:600px){{table{{font-size:13px}}}}
</style></head><body>
<header><div class="wrap">
<div><h1>{html.escape(title)}</h1>
<p class="lede">Both papers reproduce. The Lean library is clean and every SAT check agrees with the theorems. The new mathematics is a characteristic-2 Lean extension of the Lie-algebra dictionary, a closed form for Problem 5.1 when every order is 4, and <b>certified counterexamples showing that caterpillars do not always behave like stars</b> in Problem 5.3, together with a partial theorem saying exactly where they can. Drilled over both papers, the Encabulator reproduces Menet's formulas on every graph with up to 5 vertices and isolates exactly where characteristic 2 and parity matter. <b>686 of its Lean exports compile against its pinned Mathlib.</b> It certifies instances, not general theorems, and found none of the Ramsey extensions.</p></div>
<figure>{svg}<figcaption>R_cyc of ℓ nested 4-matchings. Every SAT value lies on the Fabila-Monroy–Jonsson–Valtr–Wood staircase. The Encabulator's recurrence fit on ℓ ≤ 6 was flagged “sample only” and is refuted at ℓ = 7.</figcaption></figure>
</div></header>
<nav><div class="wrap">{nav}</div></nav>
<main><div class="wrap">{body}</div></main>
{script}
</body></html>'''
open(f'{D}/report.html', 'w', encoding='utf-8').write(page)
print('written', len(page))
