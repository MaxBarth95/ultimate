import json,glob,re,collections,sys,os
d='/tmp/claude-1000/s/371335956115/scratchpad/s10/out'
files=glob.glob(d+'/*.cfg.json')
sym=collections.Counter(); prog=collections.defaultdict(set); lits=collections.Counter(); esc=collections.Counter()
sorts=collections.Counter(); progs_str=set()
def texts(j):
    t=list(j['declarations'])
    for g in j['graphs']:
        t+=[v['sort'] for v in g['variables']]+g['axioms']
        for e in g['edges']:
            if 'assume' in e: t.append(e['assume'])
            if 'assign' in e: t.append(e['assign']['term'])
    return t
for f in files:
    pid=os.path.basename(f)[:-9]
    try: j=json.load(open(f))
    except Exception as ex: continue
    t='\n'.join(texts(j))
    if not re.search(r'\bString\b|"|\bRegLan\b|\bre\.|\bstr\.',t): continue
    progs_str.add(pid)
    for m in re.findall(r'\((?:_ )?((?:str|re)\.[A-Za-z_.+*^<=]+|char)',t):
        sym[m]+=1; prog[m].add(pid)
    for m in re.findall(r'"(?:[^"]|"")*"',t):
        lits[m]+=1
        if '""' in m[1:-1]: esc['""']+=1
        if '\\u' in m: esc['\\u']+=1
        if '\\' in m: esc['backslash']+=1
        if any(ord(c)>126 or ord(c)<32 for c in m): esc['nonascii/ctrl']+=1
    for m in re.findall(r'\b(String|RegLan|Seq)\b',t): sorts[m]+=1
print('programs with strings/regex:',len(progs_str))
for k,v in sym.most_common(): print(f'{k:22} uses={v:6} progs={len(prog[k])}')
print('literal escape stats',dict(esc),'distinct literals',len(lits))
print('sorts',dict(sorts))
print('sample literals',[l for l,_ in lits.most_common(15)])
print('odd literals',[l for l in lits if '\\' in l or '""' in l[1:-1]][:20])
