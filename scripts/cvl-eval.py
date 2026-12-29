#!/usr/bin/env python3
"""Runs CVL tasks with Certora Prover and, after cvl2cfg.sh, with Ultimate, and compares the verdicts.

cvl-eval.py run <expected.csv> <benchmark dir> <work dir> [--jobs 4] [--only TEXT]
cvl-eval.py table <expected.csv> <work dir> [--csv FILE]

<expected.csv> has the columns spec, version, expected. The benchmark dir is a case of contracts-verification-benchmark: it
has versions/*_<version>.sol and certora/<spec>.spec, and certora/methods.spec is put in front of each spec.
A finished step (export, Certora, one file in Ultimate) is kept in the work dir, so that `run` goes on where it stopped.
SOLC, JAVA_HOME and CERTORA_FORK are as in cvl2cfg.sh; ULTIMATE is the directory of the built Ultimate.
"""
import argparse, collections, concurrent.futures as cf, csv, glob, importlib.util, json, os, re, shutil, signal, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.realpath(__file__))
REPO = os.path.dirname(HERE)
ULT = os.environ.get('ULTIMATE', REPO + '/releaseScripts/default/UAutomizer-linux')
LIMIT = 120
spec = importlib.util.spec_from_file_location('collect', HERE + '/cvl2cfg-collect.py')
collect = importlib.util.module_from_spec(spec)
spec.loader.exec_module(collect)
slots = threading.local()


def tasks(path):
    return [r for r in csv.DictReader(open(path))]


def write(path, data):
    with open(path + '.tmp', 'w') as f:
        json.dump(data, f, indent=1)
    os.replace(path + '.tmp', path)


def call(cmd, log, limit, **kw):
    """Runs [cmd] and kills it with all it started after [limit] seconds. Returns the exit code or 'timeout', and the time."""
    t0 = time.monotonic()
    with open(log, 'w') as f:
        p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, start_new_session=True, **kw)
        try:
            rc = p.wait(limit)
        except subprocess.TimeoutExpired:
            rc = 'timeout'
        try:
            os.killpg(p.pid, signal.SIGKILL)  # also solvers that are still running
        except ProcessLookupError:
            pass
        p.wait()
    return rc, round(time.monotonic() - t0, 1)


def verdict(rc, log):
    """The verdict in the output of Automizer; only its RESULT line counts as an answer."""
    m = re.search(r'^RESULT: (.*)$', log, re.M)
    if m and 'proved your program to be correct' in m.group(1):
        return 'correct'
    if m and 'proved your program to be incorrect' in m.group(1):
        return 'incorrect'
    if rc == 'timeout' or re.search(r'TimeoutResult', log):
        return 'timeout'
    if re.search(r'UnsupportedSyntaxResult|SyntaxErrorResult|TypeErrorResult', log):
        return 'rejected'
    return 'unknown' if m and 'ExceptionOrErrorResult' not in log else 'error'


def ultimate(job):
    cfg, res, tmp = job
    d = f'{tmp}/ult-{threading.get_ident()}'
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    launcher = glob.glob(ULT + '/plugins/org.eclipse.equinox.launcher_*.jar')[0]
    # an own copy, as parallel runs write to the configuration area
    shutil.copytree(ULT + '/config', d + '/config')
    log = res[:-5] + '.log'
    rc, wall = call(['java', f'-Dosgi.configuration.area={d}/config/', '-Xmx4G', '-Xss4m', '-jar', launcher, '-data', d + '/data',
                     '-tc', ULT + '/config/AutomizerStrata.xml', '-s', ULT + '/config/strata-Reach-Automizer_Default.epf',
                     '--core.toolchain.timeout.in.seconds', str(LIMIT), '-i', cfg], log, LIMIT + 20, cwd=d,
                    env=dict(os.environ, PATH=ULT + os.pathsep + os.environ['PATH']))
    write(res, {'verdict': verdict(rc, open(log, errors='replace').read()), 'wall': wall, 'exit': rc})
    shutil.rmtree(d, ignore_errors=True)


def export(job):
    d, sol = job
    shutil.rmtree(d + '/cfg', ignore_errors=True)
    rc, wall = call([HERE + '/cvl2cfg.sh', sol, d + '/rule.spec', d + '/cfg'], d + '/export.log', 400)
    write(d + '/export.json', {'exit': rc, 'wall': wall})


def certora(job):
    """Certora's own verdict: the same run, but it solves the rules instead of writing them."""
    d, sol = job
    out = d + '/certora'
    shutil.rmtree(out, ignore_errors=True)
    rc, wall = call([HERE + '/cvl2cfg.sh', sol, d + '/rule.spec', out], d + '/certora.log', 400, env=dict(os.environ, CVL_SOLVE='1'))
    rules = collect.verdicts(out + '/certora')
    write(d + '/certora.json', {'wall': wall, 'rules': rules and [[list(p), v] for p, v in rules.items()]})


def run(a):
    os.makedirs(a.work, exist_ok=True)
    work = os.path.realpath(a.work)
    ts = [t for t in tasks(a.expected) if a.only in f"{t['spec']}-{t['version']}"]
    first = []
    for t in ts:
        d = f"{work}/{t['spec']}-{t['version']}"
        os.makedirs(d + '/ult', exist_ok=True)
        sol, = glob.glob(f"{a.bench}/versions/*_{t['version']}.sol")
        with open(d + '/rule.spec', 'w') as f:
            f.write(open(f'{a.bench}/certora/methods.spec').read() + open(f"{a.bench}/certora/{t['spec']}.spec").read())
        sol = os.path.realpath(sol)
        first += [(f, (d, sol)) for f, r in ((export, 'export'), (certora, 'certora')) if not os.path.exists(f'{d}/{r}.json')]
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        list(pool.map(lambda j: j[0](j[1]), first))
        print(f'{len(first)} runs of Certora finished', flush=True)
        jobs = []
        for t in ts:
            d = f"{work}/{t['spec']}-{t['version']}"
            for cfg in sorted(glob.glob(d + '/cfg/*.cfg.json')):
                res = f'{d}/ult/{os.path.basename(cfg)[:-9]}.json'
                if not os.path.exists(res):
                    jobs.append((cfg, res, work))
        list(pool.map(ultimate, jobs))
        print(f'{len(jobs)} runs of Ultimate finished', flush=True)


def join(vs):
    """The verdict of a task from those of its rules."""
    vs = list(vs)
    return 'incorrect' if 'incorrect' in vs else 'correct' if vs and set(vs) == {'correct'} else next((v for v in vs if v != 'correct'), 'none')


# Certora proved a rule with the verdict SANITY_FAIL, but one of its checks says that the rule or invariant is trivial.
CERTORA = {'SUCCESS': 'correct', 'FAIL': 'incorrect', 'SANITY_FAIL': 'correct'}


def summary(d):
    """Per rule: name, Certora's verdict, Ultimate's, {check: Ultimate's verdict}, whether Certora left nothing to prove, and
    whether Certora calls the rule trivial."""
    settings = d + '/cfg/settings.json'
    c = json.load(open(d + '/certora.json'))['rules'] if os.path.exists(d + '/certora.json') else None
    trivial = {tuple(p) for p, v in c or [] if v == 'SANITY_FAIL'}
    c = {tuple(p): CERTORA.get(v, v) for p, v in c or []}

    def ult(f):
        r = f'{d}/ult/{f[:-9]}.json'
        return json.load(open(r))['verdict'] if os.path.exists(r) else 'none'

    def solved(f):
        return not any('error' in x for g in json.load(open(f'{d}/cfg/{f}'))['graphs'] for x in g['locations'])
    rows = {}
    if os.path.exists(settings):
        rows = {tuple(e['rule']): (ult(e['file']), {k: ult(f) for k, f in e['checks'].items()}, solved(e['file']))
                for e in json.load(open(settings))['rules']}
    return [('-'.join(p), c.get(p, 'none'), *rows.get(p, ('not exported', {}, False)), p in trivial) for p in dict.fromkeys([*c, *rows])]


def table(a):
    count, out, diff, trivial = collections.Counter(), [], [], 0
    for t in tasks(a.expected):
        name = f"{t['spec']}-{t['version']}"
        rows = summary(f'{a.work}/{name}')
        cv, uv = join(r[1] for r in rows), join(r[2] for r in rows)
        ends = [r[3][collect.VACUITY] for r in rows if collect.VACUITY in r[3]]
        out.append([t['spec'], t['version'], t['expected'], cv, uv, len(rows), sum(r[4] for r in rows), len(ends), ends.count('incorrect')])
        count[t['expected'], cv, uv] += 1
        diff += [f'{name}: {r[0]}: Certora {r[1]}, Ultimate {r[2]}' for r in rows if r[1] != r[2]]
        # "correct" for a check means trivial. Certora runs the checks only for rules that it proved.
        diff += [f'{name}: {r[0]}: trivial for Certora: {r[5]}, in Ultimate: {r[3]}' for r in rows
                 if not set(r[3].values()) <= {'correct', 'incorrect'} or r[1] == 'correct' and r[5] != ('correct' in r[3].values())]
        trivial += sum(r[5] for r in rows)
        if not t['expected'] == cv == uv:
            diff.append(f"{name}: expected {t['expected']}, Certora {cv}, Ultimate {uv}")
    if a.csv:
        with open(a.csv, 'w') as f:
            w = csv.writer(f, lineterminator='\n')
            w.writerow(['spec', 'version', 'expected', 'certora', 'ultimate', 'rules', 'nothing_to_prove', 'vacuity_checks', 'end_reachable'])
            w.writerows(out)
    for (e, c, u), n in sorted(count.items()):
        print(f'{n:4} tasks: expected {e}, Certora {c}, Ultimate {u}')
    print('{} rules, {} of them already proved by the simplifier of Certora; {} vacuity checks, {} ends reachable'.format(
        *(sum(r[i] for r in out) for i in (5, 6, 7, 8))))
    print(f'{trivial} rules are trivial for Certora, for each of which the checks in Ultimate are compared, too')
    print('\n'.join(diff) or 'no differences')


p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
sub = p.add_subparsers(dest='cmd', required=True)
r = sub.add_parser('run')
r.add_argument('expected'); r.add_argument('bench'); r.add_argument('work')
r.add_argument('--jobs', type=int, default=4); r.add_argument('--only', default='')
r.set_defaults(f=run)
t = sub.add_parser('table')
t.add_argument('expected'); t.add_argument('work'); t.add_argument('--csv')
t.set_defaults(f=table)
a = p.parse_args()
a.f(a)
