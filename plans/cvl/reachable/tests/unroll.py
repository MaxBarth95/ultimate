# unroll.py <in-loop.cfg.json> <out> <rounds>: copies the round of the loop, with the same variables, so what a round leaves behind stays
import json,sys
d=json.load(open(sys.argv[1])); g=d['graphs'][0]; n=int(sys.argv[3]); H='loop'
succ={}
for e in g['edges']: succ.setdefault(e['from'],[]).append(e)
inside,todo=set(),[H]
while todo:
    x=todo.pop()
    if x in inside: continue
    inside.add(x); todo+= [e['to'] for e in succ.get(x,[])]
before=[l for l in g['locations'] if l['id'] not in inside]; rnd=[l for l in g['locations'] if l['id'] in inside]
assert any(e['to']==H and e['from'] in inside for e in g['edges']),'no loop'
name=lambda x,i: x if x not in inside else f'{x}@{i}'
locs=list(before); edges=[]
for i in range(n):
    locs+=[{k:v for k,v in dict(l,id=name(l['id'],i)).items() if k!='loopHead'} for l in rnd]
    for e in g['edges']:
        if e['from'] in inside: edges.append(dict(e,**{'from':name(e['from'],i),'to':name(e['to'],i+1 if e['to']==H else i)}))
        elif i==0: edges.append(dict(e,to=name(e['to'],0)))
locs.append({'id':f'{H}@{n}'})
g['locations'],g['edges']=locs,edges; g['name']=g['name'].replace('-loop','-unrolled'); json.dump(d,open(sys.argv[2],'w'))
