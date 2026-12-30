# exact.py <in.cfg.json> <out.cfg.json> [<old.cfg.json>]: checks the exported file itself. Its only errors are now that a sum x + 1 that was
# written without the wrap-around reaches 2^256, so "correct" says that leaving this case out was right. Prints their number.
# With the file of an exporter that wrote every wrap-around, only the sums that differ are checked: sums of mathint may exceed 2^256.
import json, re, sys
d = json.load(open(sys.argv[1])); g = d['graphs'][0]; M = str(2 ** 256); n = 0
old = json.load(open(sys.argv[3]))['graphs'][0]['edges'] if len(sys.argv) > 3 else None
assert old is None or len(old) == len(g['edges'])
for i, e in enumerate(g['edges']): e['same'] = old is not None and old[i].get('assign') == e.get('assign')
gone = {l['id'] for l in g['locations'] if 'error' in l or 'cover' in l}
g['locations'] = [l for l in g['locations'] if l['id'] not in gone]; g['edges'] = [e for e in g['edges'] if e['to'] not in gone]
for e in list(g['edges']):
    if e.pop('same'): continue
    term = re.sub(r'\(ite \(< (\(\+ [^()]*\)) \d+\) \(\+ [^()]*\) \(- \(\+ [^()]*\) \d+\)\)', '', json.dumps(e.get('assign', {}).get('term', '')).strip('"'))
    for s in set(re.findall(r'\(\+ 1 \|[^|]+\|\)|\(\+ \|[^|]+\| 1\)', term)):
        n += 1; g['locations'].append({'id': f'wrap{n}', 'error': {'label': f'{s} is a word', 'kind': 'assert'}})
        g['edges'].append({'from': e['from'], 'to': f'wrap{n}', 'assume': f'(not (< {s} {M}))'})
d['version'] = 1; json.dump(d, open(sys.argv[2], 'w')); print(n)
