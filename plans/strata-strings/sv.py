import csv,subprocess,os,sys,concurrent.futures as cf
C='/tmp/claude-1000/s/627712271760/scratchpad/compare'
corpus={r['id']:r for r in csv.DictReader(open(C+'/in/corpus.csv'))}
heap={r['id']:r['heap'] for r in csv.DictReader(open(C+'/out/export.csv'))}
ids=[l.strip() for l in open(sys.argv[1])]
os.makedirs(sys.argv[2],exist_ok=True)
def one(i):
    cmd=['timeout','300','/home/max/Documents/GIT/Strata-fork/.lake/build/bin/strataLaurel','verify',corpus[i]['path']]
    if heap.get(i)=='1': cmd+=['--heap-api','on']
    r=subprocess.run(cmd,cwd='/home/max/Documents/GIT/Strata-fork',capture_output=True,text=True)
    open(os.path.join(sys.argv[2],i+'.txt'),'w').write(' '.join(cmd)+'\nexit %d\n'%r.returncode+r.stdout+r.stderr)
with cf.ThreadPoolExecutor(2) as ex: list(ex.map(one,ids))
print('done')
