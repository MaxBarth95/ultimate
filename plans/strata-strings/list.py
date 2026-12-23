import json,glob,re,os,csv
d='/tmp/claude-1000/s/371335956115/scratchpad/s10/out'
corpus={r['id']:r for r in csv.DictReader(open('/tmp/claude-1000/s/627712271760/scratchpad/compare/in/corpus.csv'))}
out=open('/home/max/.claude/jobs/94217fac/tmp/strprogs.csv','w'); w=csv.writer(out); w.writerow(['id','set','regex','syms','size','source'])
for f in sorted(glob.glob(d+'/*.cfg.json')):
    pid=os.path.basename(f)[:-9]; j=json.load(open(f))
    t=list(j['declarations'])
    for g in j['graphs']:
        t+=[v['sort'] for v in g['variables']]+g['axioms']
        for e in g['edges']:
            if 'assume' in e: t.append(e['assume'])
            if 'assign' in e: t.append(e['assign']['term'])
    t='\n'.join(t)
    if not re.search(r'\bString\b|"|\bRegLan\b|\bre\.|\bstr\.',t): continue
    syms=sorted(set(re.findall(r'\b((?:str|re)\.[A-Za-z_.+*^<=]+)',t)))
    c=corpus.get(pid,{})
    w.writerow([pid,c.get('set',''),int(bool(re.search(r'\bRegLan\b|\bre\.',t))),' '.join(syms),os.path.getsize(f),c.get('source','')])
