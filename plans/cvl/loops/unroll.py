# unroll.py <in.cfg.json> <out> <k>: lets each loop of the file run at most k times. The rounds use the same variables, as the loop
# does, so what a round leaves behind by mistake stays visible. Runs with more rounds are cut off.
import json, sys
d = json.load(open(sys.argv[1])); g = d['graphs'][0]; k = int(sys.argv[3])
succ = {}
for e in g['edges']: succ.setdefault(e['from'], []).append(e)
heads = [l['id'] for l in g['locations'] if l.get('loopHead')]
targets = {e['to'] for e in g['edges']}
start = g.get('initial') or g.get('entry') or next(l['id'] for l in g['locations'] if l['id'] not in targets and l['id'] in ('init',))

def reach(without):
    seen, todo = set(), [start]
    while todo:
        x = todo.pop()
        if x in seen or x == without: continue
        seen.add(x); todo += [e['to'] for e in succ.get(x, [])]
    return seen
all_ = reach(None)
under = {h: all_ - reach(h) for h in heads}      # an edge to h from here ends a round, any other one enters the loop
name = lambda x, c: x + ''.join(f'@{n}' for n in c)
kind = {l['id']: {a: b for a, b in l.items() if a not in ('id', 'loopHead')} for l in g['locations']}
first = (start, (0,) * len(heads)); seen, todo, locs, edges = {first}, [first], [], []
rename = {first: start}
while todo:
    x, c = todo.pop(); me = start if (x, c) == first else name(x, c)
    locs.append({'id': me, **kind[x]})
    for e in succ.get(x, []):
        y, n = e['to'], c
        if y in heads:
            i = heads.index(y); r = c[i] + 1 if x in under[y] else 0
            if r > k: continue
            n = c[:i] + (r,) + c[i + 1:]
        if (y, n) not in seen: seen.add((y, n)); todo.append((y, n))
        edges.append(dict(e, **{'from': me, 'to': start if (y, n) == first else name(y, n)}))
g['locations'], g['edges'] = locs, edges
json.dump(d, open(sys.argv[2], 'w'))
