import re,os,sys,glob,collections
J='/home/max/.claude/jobs/94217fac/tmp'
logs=sys.argv[1] if len(sys.argv)>1 else J+'/logs'
RES=re.compile(r'^\s+- (\w+)(?: \[Line: (\d+)\])?: (.*)$',re.M)
SV=re.compile(r'^\S+\((\d+), \d+\) \[([^\]]*)\]: (✅ pass|❌ fail|❓ unknown|🚨.*)',re.M)
tot=collections.Counter(); rows=[]
for f in sorted(glob.glob(logs+'/*.log')):
    i=os.path.basename(f)[:-4]; log=open(f,encoding='utf-8',errors='replace').read()
    sv=open(J+'/sv/'+i+'.txt').read() if os.path.exists(J+'/sv/'+i+'.txt') else ''
    svm={lab:(int(ln),v.split()[1] if v[0] in '✅❌❓' else 'error') for ln,lab,v in SV.findall(sv)}
    svline=collections.defaultdict(set)
    for lab,(ln,v) in svm.items(): svline[ln].add(v)
    err=re.search(r'ExceptionOrErrorResult: (.{0,120})',log)
    status='exit '+log.strip().splitlines()[-1].split()[-1]
    if err: rows.append((i,'ERROR',err.group(1))); tot['program ERROR']+=1
    for k,ln,msg in RES.findall(log):
        if k not in ('PositiveResult','CounterExampleResult','UnprovableResult','TimeoutResultAtElement','CoverResult','UnsupportedSyntaxResult'): continue
        m=re.search(r'\((\w+) \[([^\]]*)\]\)',msg)
        kind,lab=(m.group(1),m.group(2)) if m else ('?',None)
        u={'PositiveResult':'proved','CounterExampleResult':'cex','UnprovableResult':'unprovable','TimeoutResultAtElement':'timeout','UnsupportedSyntaxResult':'rejected'}.get(k)
        if k=='CoverResult': u='covered' if 'is reachable' in msg else 'notcovered'
        s=svm.get(lab,(None,None))[1] if lab else None
        if s is None and ln and len(svline.get(int(ln),()))==1: s=next(iter(svline[int(ln)]))
        if kind=='cover' or u in('covered','notcovered'):
            bad=(u=='covered' and s=='fail') or (u=='notcovered' and s=='pass')
        else:
            bad=(u=='cex' and s=='pass') or (u=='proved' and s=='fail')
        cls='WRONG' if bad else ('READ' if u=='cex' and s in('unknown','error',None) else 'ok')
        tot[(u,s,cls)]+=1
        if cls!='ok': rows.append((i,cls,f'{u} vs strata {s} line {ln} {lab}'))
for k,v in sorted(tot.items(),key=str): print(v,k)
for r in rows: print(*r)
