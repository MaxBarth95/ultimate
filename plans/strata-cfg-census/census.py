#!/usr/bin/env python3
"""Census of the CFG route: StrataCfgReader on every cfg-smt export of the corpus.

Usage:
  census.py run <UAutomizer-linux> <work> [jobs]   reads <work>/export.csv and <work>/json/<id>.cfg.json,
                                                   writes <work>/reader_logs/<id>.log
  census.py analyze <work> [boogie_census.csv]     writes <work>/census.csv and prints the tables

export.csv has the columns id, set (full or coverage), cfg_exit (exit code of coreToCfg).
The toolchain only reads the file (StrataCfgReader and block encoding), so no verifier runs.
A program is rejected if the reader reports an UnsupportedSyntaxResult. Its features are every construct
of the export that the reader rejects, found in the text, so that "blocked only by it" can be counted.
"""
import collections, concurrent.futures as cf, csv, glob, json, os, re, shutil, subprocess, sys, threading

TOOLCHAIN = ('<rundefinition><name>Read only</name><toolchain>'
             '<plugin id="de.uni_freiburg.informatik.ultimate.plugins.blockencoding"/></toolchain></rundefinition>\n')


def run(ult, work, jobs):
    rows = [r for r in csv.DictReader(open(os.path.join(work, 'export.csv'))) if r['cfg_exit'] == '0']
    launcher = glob.glob(os.path.join(ult, 'plugins', 'org.eclipse.equinox.launcher_*.jar'))[0]
    epf = os.path.join(ult, 'config', 'strata-Reach-Automizer_Default.epf')
    tc = os.path.join(work, 'readonly.xml')
    open(tc, 'w').write(TOOLCHAIN)
    env = dict(os.environ, PATH=ult + os.pathsep + os.environ['PATH'])
    slots, lock = list(range(jobs)), threading.Lock()
    for s in slots:
        d = os.path.join(work, 'slots', f'slot{s}')
        if not os.path.exists(d):
            os.makedirs(d)
            shutil.copytree(os.path.join(ult, 'config'), os.path.join(d, 'config'))
    logs = os.path.join(work, 'reader_logs')
    os.makedirs(logs, exist_ok=True)

    def one(p):
        with lock:
            s = slots.pop()
        try:
            d = os.path.join(work, 'slots', f'slot{s}')
            cmd = ['timeout', '300', 'java', f'-Dosgi.configuration.area={d}/config/', '-Xmx2G', '-Xss4m', '-jar',
                   launcher, '-data', f'{d}/data', '-s', epf, '-tc', tc,
                   '-i', os.path.join(work, 'json', p['id'] + '.cfg.json')]
            r = subprocess.run(cmd, capture_output=True, env=env)
        finally:
            with lock:
                slots.append(s)
        open(os.path.join(logs, p['id'] + '.log'), 'w').write(r.stdout.decode('utf-8', 'replace'))

    with cf.ThreadPoolExecutor(jobs) as ex:
        list(ex.map(one, rows))


def texts(d):
    """The SMT-LIB text of an export: declarations, sorts, axioms and edge formulas."""
    t = list(d['declarations'])
    for g in d['graphs']:
        t += [v['sort'] for v in g['variables']] + g['axioms']
        for e in g['edges']:
            if 'assume' in e:
                t.append(e['assume'])
            if 'assign' in e:
                t.append(e['assign']['term'])
    return '\n'.join(t)


def features(d):
    t = texts(d)
    f = []
    if d['version'] == 2:
        f.append('cover')
    if re.search(r'\bString\b|"', t):
        f.append('strings')
    if re.search(r'\bRegLan\b|\bre\.', t):
        f.append('regular expressions')
    return f


def cause(message):
    if 'Cover locations' in message:
        return 'cover'
    if 'RegLan' in message:
        return 'regular expressions'
    if 'String' in message or 'string literal' in message:
        return 'strings'
    return 'other: ' + message[:100]


def analyze(work, boogie=None):
    out = []
    for r in csv.DictReader(open(os.path.join(work, 'export.csv'))):
        row = dict(id=r['id'], set=r['set'], status='', cause='', features='', abstraction=0, errors=0)
        if r['cfg_exit'] != '0':
            row['status'] = 'writer exit ' + r['cfg_exit']
        else:
            log = open(os.path.join(work, 'reader_logs', r['id'] + '.log'), encoding='utf-8', errors='replace').read()
            kinds = set(re.findall(r'^  - (\w+Result)', log, flags=re.M)) - {'StatisticsResult', 'BenchmarkResult'}
            d = json.load(open(os.path.join(work, 'json', r['id'] + '.cfg.json')))
            row['abstraction'] = sum(1 for g in d['graphs'] for e in g['edges'] if 'abstraction' in e)
            row['errors'] = sum(1 for g in d['graphs'] for l in g['locations'] if 'error' in l)
            if 'UnsupportedSyntaxResult' in kinds:
                m = re.search(r'Unsupported Syntax: (.*)', log)
                row['status'], row['cause'] = 'rejected', cause(m.group(1) if m else '?')
                row['features'] = ';'.join(features(d))
            elif kinds - {'PositiveResult', 'AllSpecificationsHoldResult'}:
                row['status'] = ','.join(sorted(kinds))
            else:
                row['status'] = 'accepted'
        out.append(row)
    w = csv.DictWriter(open(os.path.join(work, 'census.csv'), 'w', newline=''), fieldnames=list(out[0]))
    w.writeheader()
    w.writerows(out)

    print('status:', dict(collections.Counter(r['status'] for r in out)))
    rej = [r for r in out if r['status'] == 'rejected']
    print('first cause (all, full set):')
    for k, v in collections.Counter(r['cause'] for r in rej).most_common():
        print(f'  {k}: {v}, {sum(1 for r in rej if r["cause"] == k and r["set"] == "full")}')
    uses, alone = collections.Counter(), collections.Counter()
    for r in rej:
        fs = [f for f in r['features'].split(';') if f]
        uses.update(fs)
        if len(fs) == 1:
            alone[fs[0]] += 1
    print('feature: programs that use it, blocked only by it')
    for k, v in uses.most_common():
        print(f'  {k}: {v}, {alone[k]}')
    print('combinations:', collections.Counter(r['features'] for r in rej).most_common())
    acc = [r for r in out if r['status'] == 'accepted']
    print('accepted with an abstraction edge:', sum(1 for r in acc if r['abstraction']),
          '; without an error location:', sum(1 for r in acc if not r['errors']))
    if boogie:
        b = {r['id']: r for r in csv.DictReader(open(boogie))}
        cross = collections.Counter((b[r['id']]['status'] if r['id'] in b else '-', r['status']) for r in out)
        print('Boogie route x CFG route:')
        for k, v in sorted(cross.items()):
            print(f'  {k}: {v}')
        gained = collections.Counter()
        for r in out:
            if r['status'] == 'accepted' and b.get(r['id'], {}).get('status') == 'rejected':
                gained.update(f for f in b[r['id']]['features'].split(';') if f)
        print('Boogie-route features of programs that only the CFG route accepts:', gained.most_common())


if __name__ == '__main__':
    if sys.argv[1] == 'run':
        run(os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 4)
    else:
        analyze(os.path.abspath(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else None)
