#!/usr/bin/env python3
"""Step 7 evaluation driver. See run.sh for usage; all paths come from the command line.

Stages (each is skipped when its output file exists, so a run can be resumed; delete the file to redo it):
  corpus.csv      the programs: .core.st files and the extracted embedded programs (extract.py)
  exporter.csv    strataToBoogie on every program (exit code, first diagnostic); STRATA_TO_BOOGIE_DUMP kept
  standalone.csv  `strata verify --type-check` on every program (with --heap-api on if it asks for it)
  automizer.csv   Automizer (AutomizerBpl.xml and --settings of the regression folder) on the full set
  strata.csv      `strata verify --solver z3` on the full set
  results.csv     everything joined, one row per distinct program (the raw results of evaluation.md)
"""
import argparse, concurrent.futures as cf, csv, glob, json, os, re, shutil, subprocess, sys, threading, time

def sh(cmd, timeout, env=None, cwd=None):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=timeout, env=env, cwd=cwd)
        return p.returncode, p.stdout.decode('utf-8', 'replace'), p.stderr.decode('utf-8', 'replace'), time.time() - t0
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b'').decode('utf-8', 'replace')
        return 'timeout', out, (e.stderr or b'').decode('utf-8', 'replace'), time.time() - t0

def write_csv(path, rows, fields):
    with open(path, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction='ignore')
        w.writeheader(); w.writerows(rows)

def read_csv(path):
    with open(path, newline='') as f:
        return list(csv.DictReader(f))

# ---------------------------------------------------------------- corpus
def corpus(a, work):
    out = os.path.join(work, 'corpus.csv')
    if os.path.exists(out): return read_csv(out)
    here = os.path.dirname(os.path.abspath(__file__))
    subprocess.run([sys.executable, '-I', os.path.join(here, 'extract.py'), a.strata_src, work], check=True)
    rows = []
    files = sorted(glob.glob(os.path.join(a.strata_src, 'Examples', '*.core.st')))
    files += sorted(f for f in glob.glob(os.path.join(a.strata_src, 'StrataTest', '**', '*.core.st'), recursive=True)
                    if '/reject/' not in f)
    for f in files:
        rel = os.path.relpath(f, a.strata_src)
        rows.append(dict(id='f_' + re.sub(r'[^A-Za-z0-9]+', '_', rel[:-len('.core.st')]), set='full', source=rel,
                         path=f, kind='file', defname=''))
    occ = read_csv(os.path.join(work, 'programs.csv'))
    first = {}
    for o in occ:  # one row per distinct program; the full set wins over the coverage set
        src = f"{o['file']}#{o['index']}@{o['line']}"
        if o['id'] not in first:
            first[o['id']] = dict(id='e_' + o['id'], set=o['set'], source=src, path=os.path.join(work, 'programs',
                                  o['id'] + '.core.st'), kind=o['kind'], defname=o['defname'], also='')
        else:
            r = first[o['id']]
            if o['set'] == 'full' and r['set'] == 'coverage':
                r['set'] = 'full'; r['also'] = r['source']; r['source'] = src
            else:
                r['also'] = (r['also'] + ' ' + src).strip()
    rows += list(first.values())
    write_csv(out, rows, ['id', 'set', 'source', 'path', 'kind', 'defname', 'also'])
    return read_csv(out)

# ---------------------------------------------------------------- exporter
def feature_of(msg):
    """The first unsupported feature, normalised for grouping."""
    m = re.sub(r'^unsupported: ', '', msg)
    m = re.sub(r"`[^`]*`", '`_`', m) if not re.search(r'\(([^)]*)\)\s*$', m) else m
    paren = re.search(r'\(([^()]*)\)\s*$', m)
    if paren: return paren.group(1)
    return m[:90]

def exporter(a, work, progs):
    out = os.path.join(work, 'exporter.csv')
    if os.path.exists(out): return {r['id']: r for r in read_csv(out)}
    os.makedirs(os.path.join(work, 'bpl'), exist_ok=True)
    def one(p):
        bpl = os.path.join(work, 'bpl', p['id'] + '.bpl')
        env = dict(os.environ, STRATA_TO_BOOGIE_DUMP=os.path.join(work, 'bpl', p['id'] + '.dump.core.st'))
        rc, so, se, t = sh([a.exporter, p['path'], bpl], 60, env=env)
        diag = {}
        for line in so.splitlines():
            try: diag = json.loads(line); break
            except ValueError: pass
        msg = diag.get('message', '') or (se.strip().splitlines() or [''])[-1]
        cls = {0: 'exported', 1: 'parse/type error', 3: 'internal error', 4: 'unsupported'}.get(rc, f'crash ({rc})')
        return dict(id=p['id'], exp_exit=rc, exp_class=cls, exp_kind=diag.get('kind', ''),
                    exp_line=(diag.get('range') or {}).get('startLine', ''), exp_msg=msg.replace('\n', ' ')[:400],
                    exp_feature=feature_of(msg) if rc == 4 else '', exp_time=f'{t:.2f}')
    with cf.ThreadPoolExecutor(a.jobs_export) as ex:
        rows = list(ex.map(one, progs))
    write_csv(out, rows, list(rows[0].keys()))
    return {r['id']: r for r in rows}

# ---------------------------------------------------------------- standalone check
def standalone(a, work, progs, exp):
    out = os.path.join(work, 'standalone.csv')
    if os.path.exists(out): return {r['id']: r for r in read_csv(out)}
    todo = progs  # all of them: also shows programs the exporter accepts and Strata rejects, or vice versa
    def one(p):
        rc, so, se, t = sh([a.strata, 'verify', '--type-check', p['path']], 60)
        txt = so + se
        if 'hosted heap vocabulary' in txt or 'Unknown variable $__heap' in txt:
            rc2, so2, se2, _ = sh([a.strata, 'verify', '--type-check', '--heap-api', 'on', p['path']], 60)
            ok2 = rc2 == 0
            return dict(id=p['id'], strata_tc='accepted with --heap-api on' if ok2 else 'rejected (heap API)',
                        strata_tc_msg=first_error(txt))
        ok = rc == 0
        return dict(id=p['id'], strata_tc='accepted' if ok else 'rejected', strata_tc_msg=first_error(txt))
    with cf.ThreadPoolExecutor(a.jobs_export) as ex:
        rows = list(ex.map(one, todo))
    write_csv(out, rows, ['id', 'strata_tc', 'strata_tc_msg'])
    return {r['id']: r for r in rows}

def first_error(txt):
    lines = [l for l in txt.splitlines() if l.strip() and l.strip() != 'Successfully parsed.']
    return ' '.join(lines[:3])[:300]

# ---------------------------------------------------------------- Automizer
RES = re.compile(r'^\s+- (\w+)(?: \[Line: (\d+)\])?: (.*)$', re.M)

def parse_automizer(rc, log):
    m = re.search(r'^RESULT: (.*)$', log, re.M)
    results = [(k, ln, msg) for k, ln, msg in RES.findall(log)
               if k not in ('StatisticsResult', 'ProcedureContractResult', 'AllSpecificationsHoldResult',
                            'InvariantResult', 'BenchmarkResult', 'GenericResult', 'LoopInvariantResult')]
    kinds = {k for k, _, _ in results}
    if rc == 'timeout': verdict = 'TIMEOUT'
    elif not m: verdict = 'ERROR'
    elif 'proved your program to be correct' in m.group(1): verdict = 'SAFE'
    elif 'proved your program to be incorrect' in m.group(1): verdict = 'UNSAFE'
    elif 'UnsupportedSyntaxResult' in kinds: verdict = 'rejected'
    elif kinds & {'SyntaxErrorResult', 'TypeErrorResult'}: verdict = 'rejected (parse/type)'
    elif kinds & {'TimeoutResultAtElement', 'TimeoutResult'} or 'Timeout' in m.group(1): verdict = 'TIMEOUT'
    elif kinds & {'UnprovableResult'}: verdict = 'UNKNOWN'
    elif kinds & {'ExceptionOrErrorResult'}: verdict = 'ERROR'
    else: verdict = 'UNKNOWN'
    detail = []
    for k, ln, msg in results:
        short = {'PositiveResult': 'ok', 'CounterExampleResult': 'CEX', 'UnprovableResult': 'unprovable',
                 'TimeoutResultAtElement': 'timeout', 'UnsupportedSyntaxResult': 'unsupported',
                 'ExceptionOrErrorResult': 'error'}.get(k, k)
        msg = re.sub(r' (can be violated|always holds)$', '', msg)
        detail.append(f'{short}@{ln}:{msg}' if ln else f'{short}:{msg}')
    return verdict, '; '.join(detail)

def reparse(out, logsuffix, work, fn):
    """Recompute the verdict columns of a stage from its logs (after a parser change); keeps the times."""
    rows = read_csv(out)
    for r in rows:
        r.update(fn(r, open(os.path.join(work, 'logs', r['id'] + logsuffix)).read()))
    write_csv(out, rows, list(rows[0].keys()))
    return {r['id']: r for r in rows}

def automizer(a, work, progs):
    out = os.path.join(work, 'automizer.csv')
    if os.path.exists(out) and a.reparse:
        return reparse(out, '.ultimate.log', work, lambda r, log: dict(zip(
            ('ult', 'ult_detail'), parse_automizer('timeout' if r['ult'] == 'TIMEOUT' and 'RESULT:' not in log
                                                  else 0, log))))
    if os.path.exists(out): return {r['id']: r for r in read_csv(out)}
    logs = os.path.join(work, 'logs'); os.makedirs(logs, exist_ok=True)
    launcher = glob.glob(os.path.join(a.automizer, 'plugins', 'org.eclipse.equinox.launcher_*.jar'))[0]
    env = dict(os.environ, PATH=a.automizer + os.pathsep + os.path.dirname(os.path.abspath(a.exporter)) + os.pathsep
               + os.environ['PATH'])
    slots = list(range(a.jobs_automizer)); lock = threading.Lock()
    for s in slots:
        d = os.path.join(work, f'ult{s}')
        if not os.path.exists(d):
            os.makedirs(d); shutil.copytree(os.path.join(a.automizer, 'config'), os.path.join(d, 'config'))
    def one(p):
        with lock: s = slots.pop()
        try:
            d = os.path.join(work, f'ult{s}')
            cmd = ['timeout', str(a.timeout + 30), 'java', f'-Dosgi.configuration.area={d}/config/', '-Xmx4G',
                   '-Xss4m', '-jar', launcher, '-data', f'{d}/data', '-tc', os.path.join(a.regdir, 'AutomizerBpl.xml'),
                   '-s', os.path.join(a.regdir, a.settings), '--core.toolchain.timeout.in.seconds',
                   str(a.timeout), '-i', p['path']]
            rc, so, se, t = sh(cmd, a.timeout + 40, env=env)
            if rc == 124: rc = 'timeout'
        finally:
            with lock: slots.append(s)
        open(os.path.join(logs, p['id'] + '.ultimate.log'), 'w').write(so + se)
        v, detail = parse_automizer(rc, so + se)
        print(f"[ult] {p['id']} {v} {t:.0f}s", file=sys.stderr, flush=True)
        return dict(id=p['id'], ult=v, ult_detail=detail[:600], ult_time=f'{t:.1f}')
    with cf.ThreadPoolExecutor(a.jobs_automizer) as ex:
        rows = list(ex.map(one, progs))
    write_csv(out, rows, list(rows[0].keys()))
    return {r['id']: r for r in rows}

# ---------------------------------------------------------------- strata verify
SV = re.compile(r'\[([^\]]*)\]: (✅|❌|❓|🚨|🔶|➕|✖️|➖|✔️)\s*(.*)$', re.M)

def parse_strata(rc, txt):
    obs = SV.findall(txt)
    npass = sum(1 for _, e, _ in obs if e == '✅')
    nfail = sum(1 for _, e, _ in obs if e == '❌')
    nunk = len(obs) - npass - nfail
    if rc == 'timeout': v = 'timeout'
    elif nfail: v = 'some fail'
    elif nunk: v = 'unknown'
    elif obs or re.search(r'All \d+ goals passed', txt): v = 'all pass'
    else: v = 'error'
    bad = [f'{l}:{"fail" if e == "❌" else "unknown"}' for l, e, _ in obs if e != '✅']
    return v, f'{npass}/{nfail}/{nunk}', '; '.join(bad)[:500]

def strata_verify(a, work, progs):
    out = os.path.join(work, 'strata.csv')
    if os.path.exists(out) and a.reparse:
        def fn(r, txt):
            v, counts, bad = parse_strata('timeout' if r['sv'] == 'timeout' else 0, txt)
            return dict(sv=v, sv_counts=counts, sv_detail=first_error(txt) if v == 'error' else bad)
        return reparse(out, '.strata.log', work, fn)
    if os.path.exists(out): return {r['id']: r for r in read_csv(out)}
    logs = os.path.join(work, 'logs'); os.makedirs(logs, exist_ok=True)
    env = dict(os.environ, PATH=a.automizer + os.pathsep + os.environ['PATH'])
    def one(p):
        cmd = [a.strata, 'verify', '--solver', 'z3', p['path']]
        rc, so, se, t = sh(cmd, a.timeout, env=env)
        txt = so + se; flag = ''
        if 'hosted heap vocabulary' in txt or 'Unknown variable $__heap' in txt:
            flag = '--heap-api on'
            rc, so, se, t = sh(cmd[:2] + ['--heap-api', 'on'] + cmd[2:], a.timeout, env=env)
            txt = so + se
        if 'Expected every procedure body to be structured' in txt:  # the default --vcgen wp refuses CFG bodies
            flag = (flag + ' --vcgen symexec').strip()
            rc, so, se, t = sh(cmd[:2] + flag.split() + cmd[2:], a.timeout, env=env)
            txt = so + se
        open(os.path.join(logs, p['id'] + '.strata.log'), 'w').write(txt)
        v, counts, bad = parse_strata(rc, txt)
        if v == 'error': bad = first_error(txt)
        print(f"[sv] {p['id']} {v} {t:.0f}s", file=sys.stderr, flush=True)
        return dict(id=p['id'], sv=v, sv_counts=counts, sv_detail=bad, sv_flags=flag, sv_time=f'{t:.1f}')
    with cf.ThreadPoolExecutor(a.jobs_strata) as ex:
        rows = list(ex.map(one, progs))
    write_csv(out, rows, list(rows[0].keys()))
    return {r['id']: r for r in rows}

# ---------------------------------------------------------------- guard_msgs cross-check
def guard(a, progs):
    """For embedded programs bound by `def NAME := #strata ...`, Strata's expected verifier output: the
    `/-- ... -/` block of the first `#guard_msgs in #eval ...verify... NAME` in the same file, summarised."""
    res = {}
    for p in progs:
        if not p['defname'] or p['kind'] != 'block': continue
        f = p['source'].split('#')[0]
        src = open(os.path.join(a.strata_src, f), encoding='utf-8').read()
        pat = re.compile(r'/--(?:(?!-/).)*?-/\s*#guard_msgs[^\n]*\n\s*#eval[^\n]*verify[^\n]*\b' +
                         re.escape(p['defname']) + r'\b[^\n]*', re.S)
        m = pat.search(src)
        if not m: continue
        body = m.group(0)
        call = body[body.rfind('#eval'):]
        rs = re.findall(r'Result: (✅|❌|❓|🚨)', body)
        np_, nf, nu = rs.count('✅'), rs.count('❌'), len(rs) - rs.count('✅') - rs.count('❌')
        v = 'some fail' if nf else 'unknown' if nu else 'all pass' if np_ else \
            'error' if re.search(r'(?i)error', body) else ''
        if v: res[p['id']] = dict(guard=v, guard_counts=f'{np_}/{nf}/{nu}', guard_call=call.strip()[:150])
    return res

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--exporter', required=True); ap.add_argument('--automizer', required=True)
    ap.add_argument('--strata', required=True); ap.add_argument('--strata-src', required=True)
    ap.add_argument('--regdir', required=True); ap.add_argument('--work', required=True)
    ap.add_argument('--timeout', type=int, default=60)
    ap.add_argument('--settings', default='AutomizerBpl.epf',
                    help='Automizer settings file in the regression folder, e.g. AutomizerBpl-Strata.epf')
    ap.add_argument('--jobs-automizer', type=int, default=4); ap.add_argument('--jobs-strata', type=int, default=4)
    ap.add_argument('--jobs-export', type=int, default=6)
    ap.add_argument('--only', help='comma-separated ids of full-set programs (for reruns into a fresh --work)')
    ap.add_argument('--reparse', action='store_true', help='recompute verdicts of existing stages from their logs')
    ap.add_argument('--upto', choices=['exporter', 'all'], default='all',
                    help='exporter: stop after the exporter and standalone stages')
    a = ap.parse_args()
    work = os.path.abspath(a.work); os.makedirs(work, exist_ok=True)
    progs = corpus(a, work)
    exp = exporter(a, work, progs)
    st = standalone(a, work, progs, exp)
    if a.upto == 'exporter': return
    full = [p for p in progs if p['set'] == 'full']
    if a.only: full = [p for p in full if p['id'] in a.only.split(',')]
    ult = automizer(a, work, full)
    sv = strata_verify(a, work, full)
    g = guard(a, full)
    rows = []
    for p in progs:
        r = dict(p); r.update(exp.get(p['id'], {})); r.update(st.get(p['id'], {}))
        r.update(ult.get(p['id'], {})); r.update(sv.get(p['id'], {})); r.update(g.get(p['id'], {}))
        r.pop('path', None); rows.append(r)
    fields = ['id', 'set', 'source', 'kind', 'defname', 'also', 'exp_exit', 'exp_class', 'exp_kind', 'exp_line',
              'exp_feature', 'exp_msg', 'exp_time', 'strata_tc', 'strata_tc_msg', 'ult', 'ult_detail', 'ult_time',
              'sv', 'sv_counts', 'sv_detail', 'sv_flags', 'sv_time', 'guard', 'guard_counts', 'guard_call']
    write_csv(os.path.join(work, 'results.csv'), rows, fields)
    print(f'wrote {os.path.join(work, "results.csv")}', file=sys.stderr)

if __name__ == '__main__':
    main()
