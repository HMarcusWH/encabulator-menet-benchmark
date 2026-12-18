#!/usr/bin/env python3
"""Count the Encabulator tools/call requests in the JSON-RPC transcripts, by tool, and the errors."""
import collections, gzip, json, sys
from pathlib import Path

T = Path(__file__).resolve().parents[1] / 'encabulator' / 'transcripts'
calls, errors, server = collections.Counter(), [], set()
for p in sorted(T.glob('*.jsonl.gz')):
    for line in gzip.open(p, 'rt', encoding='utf-8'):
        r = json.loads(line)
        req, resp = r['request'], r['response']
        if req.get('method') == 'initialize':
            info = resp.get('result', {}).get('serverInfo', {})
            server.add((info.get('name'), info.get('version')))
        if req.get('method') != 'tools/call':
            continue
        name = req['params']['name']
        calls[name] += 1
        if 'error' in resp or resp.get('result', {}).get('isError'):
            errors.append((p.name, req.get('id'), name))
print('server:', sorted(server))
for name, n in calls.most_common():
    print(f'{name:<24}{n:>6}')
print(f'{"total":<24}{sum(calls.values()):>6}')
print('errors:', len(errors), errors[:5])
sys.exit(1 if errors else 0)
