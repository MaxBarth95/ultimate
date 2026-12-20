#!/usr/bin/env python3
"""Step 14: what the plugin rejects, in every program of the corpus that Strata accepts.

Since step 13 the exporter refuses nothing that Strata accepts (PLAN.md, "Who supports what"), so the census of
unsupported constructs moves from the exporter (census.py, step 9) to the plugin: StrataSupportChecker reports every
construct it rejects, not only the first, as one UnsupportedSyntaxResult each.

Usage: plugin_census.py <strataToBoogie> <UAutomizer-linux dir> <step-8 work dir> <out dir> [jobs]
       plugin_census.py --analyze <out dir>

Runs Ultimate with a toolchain that only prints Boogie (so StrataCoreSource runs the exporter and the checker) on every
program of <work dir>/corpus.csv that `strata verify --type-check` accepts (standalone.csv), with or without
`--heap-api on`. Writes <out dir>/plugin_census.csv, one row per program: id, set, status (`accepted` when the
plugin rejects nothing, `rejected`, or the kinds of other error results), features (the classified rejections,
`;`-separated, in order of first occurrence), messages (all rejections, `|`-separated). Then prints the tables of
census.md: see analyze().
"""
import csv, concurrent.futures as cf, glob, os, re, shutil, subprocess, sys, threading
from collections import Counter

# Ordered: the first pattern that matches names the feature. The messages are StrataSupportChecker's.
FEATURES = [
    (r'^`cover`', 'cover'),
    (r'application of `rec` function `[^`]*` to arguments that are not ground', 'rec function applied to non-ground arguments'),
    (r"Strata's evaluator|value .* not computed|no value", 'rec function: value at ground arguments not computed'),
    (r'`rec` function `[^`]*` (without parameters|marked unverified|without a body)', 'rec function without parameters, body or verification'),
    (r'strings are not supported|string literal', 'strings'),
    (r'regular expressions are not supported', 'regular expressions'),
    (r'sequences are not supported', 'sequences'),
    (r'sets are not supported', 'sets'),
    (r'only select, update and constant maps', 'map operation'),
    (r'function-typed values and lambdas', 'lambdas, function-typed values'),
    (r'a type that contains a function type', 'quantifier over a function type'),
    (r'datatype facts cover only|^`(forall|exists)` over', 'datatype quantifier that needs a witness'),
    (r'datatype `[^`]*` with type parameters|^type `[^`]*` with parameters', 'parametric types and datatypes'),
    (r'^polymorphic procedure', 'polymorphic procedure'),
    (r'^polymorphic lemma', 'polymorphic lemma'),
    (r'^polymorphic function', 'polymorphic function'),
    (r'^quantifier over a type variable', 'quantifier over a type variable'),
    (r'after the first procedure or lemma', 'axiom or distinct after the first procedure'),
    (r"Strata's own, which Ultimate does not support|^literal `", "other operator or literal of Strata's"),
]

TOOLCHAIN = ('<rundefinition><name>Print Boogie</name><toolchain>'
             '<plugin id="de.uni_freiburg.informatik.ultimate.boogie.printer"/></toolchain></rundefinition>\n')


def feature(msg):
    msg = re.sub(r'^unsupported: ', '', msg)
    for pat, name in FEATURES:
        if re.search(pat, msg): return name
    return 'other: ' + msg[:70]


def read_csv(path):
    with open(path, newline='') as f: return list(csv.DictReader(f))


def run(exporter, ult, work, out, jobs):
    os.makedirs(out, exist_ok=True)
    corpus = read_csv(os.path.join(work, 'corpus.csv'))
    stand = {r['id']: r for r in read_csv(os.path.join(work, 'standalone.csv'))}
    progs = [p for p in corpus if stand[p['id']]['strata_tc'].startswith('accepted')]
    launcher = glob.glob(os.path.join(ult, 'plugins', 'org.eclipse.equinox.launcher_*.jar'))[0]
    tc = os.path.join(out, 'printer.xml'); open(tc, 'w').write(TOOLCHAIN)
    env = dict(os.environ, PATH=ult + os.pathsep + os.path.dirname(os.path.abspath(exporter)) + os.pathsep
               + os.environ['PATH'])
    slots = list(range(jobs)); lock = threading.Lock()
    for s in slots:
        d = os.path.join(out, f'slot{s}')
        if not os.path.exists(d): os.makedirs(d); shutil.copytree(os.path.join(ult, 'config'), os.path.join(d, 'config'))
    logs = os.path.join(out, 'logs'); os.makedirs(logs, exist_ok=True)

    def one(p):
        with lock: s = slots.pop()
        try:
            d = os.path.join(out, f'slot{s}')
            epf = os.path.join(d, 'p.epf')
            open(epf, 'w').write('file_export_version=3.0\n'
                                 '/instance/de.uni_freiburg.informatik.ultimate.boogie.printer/Save\\ file\\ in\\ '
                                 'source\\ directory=false\n'
                                 f'/instance/de.uni_freiburg.informatik.ultimate.boogie.printer/Output\\ directory={d}\n')
            r = subprocess.run(['timeout', '300', 'java', f'-Dosgi.configuration.area={d}/config/', '-Xmx2G',
                                '-Xss4m', '-jar', launcher, '-data', f'{d}/data', '-tc', tc, '-s', epf, '-i',
                                p['path']], capture_output=True, env=env)
            log = r.stdout.decode('utf-8', 'replace')
        finally:
            with lock: slots.append(s)
        open(os.path.join(logs, p['id'] + '.log'), 'w').write(log)
        res = [(a, b) for a, b in re.findall(r'  - (\w+Result)[^\n]*\n    ([^\n]*)', log)
               if a != 'StatisticsResult']
        msgs = [b for a, b in res if a == 'UnsupportedSyntaxResult']
        other = sorted({a for a, _ in res if a != 'UnsupportedSyntaxResult'})
        status = ','.join(other) if other else 'rejected' if msgs else 'accepted'
        return dict(id=p['id'], set=p['set'], status=status,
                    features=';'.join(dict.fromkeys(feature(m) for m in msgs)), messages='|'.join(msgs))

    with cf.ThreadPoolExecutor(jobs) as ex:
        rows = list(ex.map(one, progs))
    with open(os.path.join(out, 'plugin_census.csv'), 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=['id', 'set', 'status', 'features', 'messages'])
        w.writeheader(); w.writerows(rows)
    analyze(rows)


def analyze(rows):
    P = print
    for r in rows:  # classify again, so that a changed classifier needs no new run
        msgs = [m for m in r['messages'].split('|') if m]
        r['features'] = ';'.join(dict.fromkeys(feature(m) for m in msgs))
    P(f"programs: {len(rows)}; {dict(Counter(r['status'] for r in rows))}")
    rej = [r for r in rows if r['features']]
    sets = {r['id']: set(r['features'].split(';')) for r in rej}
    full = {r['id'] for r in rej if r['set'] == 'full'}
    feats = Counter(f for s in sets.values() for f in s)
    P('\n| Feature | Programs that use it | Blocked only by it | of them in the full set |')
    P('|---|---|---|---|')
    for f, n in feats.most_common():
        o = sum(1 for s in sets.values() if s == {f})
        of = sum(1 for i, s in sets.items() if s == {f} and i in full)
        P(f'| {f} | {n} | {o} | {of} |')
    P(f"\nfeatures per rejected program: {dict(sorted(Counter(len(s) for s in sets.values()).items()))}")
    P('\n| Round | Lift | Programs unblocked | Cumulative |')
    P('|---|---|---|---|')
    left, lifted, total = dict(sets), set(), 0
    for k in range(1, 13):
        cands = Counter(f for s in left.values() for f in s - lifted)
        best, gain = None, -1
        for f in cands:
            g = sum(1 for s in left.values() if s <= lifted | {f})
            if g > gain: best, gain = f, g
        if best is None: break
        lifted.add(best)
        done = [i for i, s in left.items() if s <= lifted]
        for i in done: del left[i]
        total += len(done)
        P(f'| {k} | {best} | {len(done)} | {total} |')
    pairs = Counter(tuple(sorted(s)) for s in sets.values() if len(s) == 2)
    P('\n| Exactly these two features | Programs |')
    P('|---|---|')
    for (a, b), n in pairs.most_common(12): P(f'| {a} + {b} | {n} |')
    other = Counter(f for s in sets.values() for f in s if f.startswith('other: '))
    if other: P(f'\nunclassified: {dict(other)}')


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--analyze':
        analyze(read_csv(os.path.join(sys.argv[2], 'plugin_census.csv'))); return
    if len(sys.argv) not in (5, 6): print(__doc__); sys.exit(2)
    exporter, ult, work, out = [os.path.abspath(a) for a in sys.argv[1:5]]
    run(exporter, ult, work, out, int(sys.argv[5]) if len(sys.argv) == 6 else 6)


if __name__ == '__main__':
    main()
