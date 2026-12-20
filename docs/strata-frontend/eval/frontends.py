#!/usr/bin/env python3
"""Other languages through Strata into Ultimate: Python (Strata-Python) and Laurel. See frontends.sh for usage.

For each program (`--program LANG:FILE`, repeatable, or `--list FILE` with one `LANG:FILE` per line):
  core      Strata's own front end: Python via `py_to_strata` and `pyAnalyzeLaurel`, Laurel via `strata laurelAnalyze`,
            both with `--keep-all-files`. Strata's verdict comes from this run; the Core program handed to Ultimate is
            the one the first Core phase (`typeCheck`) writes, `<base>.1.typeCheck.core.st`, printed by Strata's
            `Core.formatProgram`. (`strata laurelToCore` prints a debug dump that does not parse.)
  reparse   `strata verify --type-check` on that file: does Strata's printed Core parse and type-check again?
  export    `strataToBoogie` on it (exit code, first diagnostic).
  ult       Automizer (AutomizerBpl.xml/.epf of the regression folder) on the .core.st: verdict, or the plugin's
            rejections (UnsupportedSyntaxResult messages).
  pruned    Experiment, not part of the frontend: the same Core with the front end's prelude pruned to what the
            program reaches (prune_core below), then reparse and Automizer again. It measures how far a program gets
            once declarations it never uses no longer block it.

Each stage writes <work>/<stage>.csv and is skipped when that file exists, so a run can be resumed. Logs go to
<work>/logs, intermediate files to <work>/files/<id>/. The joined table is <work>/frontends.csv.
"""
import argparse, collections, csv, glob, os, re, shutil, subprocess, sys, time
csv.field_size_limit(sys.maxsize)

def sh(cmd, timeout, env=None, cwd=None):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=timeout, env=env, cwd=cwd)
        return p.returncode, p.stdout.decode('utf-8', 'replace'), p.stderr.decode('utf-8', 'replace'), time.time() - t0
    except subprocess.TimeoutExpired as e:
        return 'timeout', (e.stdout or b'').decode('utf-8', 'replace'), (e.stderr or b'').decode('utf-8', 'replace'), \
            time.time() - t0

def write_csv(path, rows, fields):
    with open(path, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction='ignore')
        w.writeheader(); w.writerows(rows)

def read_csv(path):
    with open(path, newline='') as f:
        return list(csv.DictReader(f))

def log(work, pid, stage, text):
    d = os.path.join(work, 'logs'); os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, f"{pid.replace('/', '__')}.{stage}.log"), 'w') as f: f.write(text)

def stage(work, name, progs, fields, fn):
    out = os.path.join(work, name + '.csv')
    if os.path.exists(out): return {r['id']: r for r in read_csv(out)}
    rows = []
    for p in progs:
        r = dict(id=p['id']); r.update(fn(p))
        print(f"[{name}] {p['id']} " + ' '.join(f'{k}={r.get(k, "")}' for k in fields[1:3]), file=sys.stderr, flush=True)
        rows.append(r)
    write_csv(out, rows, fields)
    return {r['id']: r for r in rows}

# ---------------------------------------------------------------- Strata's verdicts
def python_verdict(rc, out):
    """pyAnalyzeLaurel prints `RESULT: <category>` and `DETAIL: <text>` (StrataPython/Cli.lean)."""
    m = re.findall(r'^RESULT: (.*)$', out, re.M)
    d = re.findall(r'^DETAIL: (.*)$', out, re.M)
    if rc == 'timeout': return 'timeout', ''
    return (m[-1] if m else f'no RESULT (exit {rc})'), (d[-1] if d else out.strip().splitlines()[-1:][0][:200]
                                                         if out.strip() else '')

def laurel_verdict(rc, out, user_labels):
    """laurelAnalyze prints one record per obligation: `label: { satisfiabilityProperty := ..., validityProperty := X`.
    Only the obligations of the program's own procedures count (labels in user_labels, None = all)."""
    if rc == 'timeout': return 'timeout', ''
    if rc != 0: return f'error (exit {rc})', out.strip().splitlines()[-1:][0][:200] if out.strip() else ''
    res = collections.Counter(); failed = []
    for label, val in re.findall(r'^(\S.*?): \{ satisfiabilityProperty := .*?\n\s*validityProperty := '
                                 r'Imperative\.SMT\.Result\.(\w+)', out, re.M):
        if user_labels is not None and label not in user_labels: continue
        k = {'unsat': 'pass', 'sat': 'fail'}.get(val, 'unknown'); res[k] += 1
        if k == 'fail': failed.append(label)
    v = 'Failures found' if res['fail'] else 'Inconclusive' if res['unknown'] else 'Analysis success'
    return v, ', '.join(f'{k} {n}' for k, n in sorted(res.items())) + (f'; failed {failed}' if failed else '')

# ---------------------------------------------------------------- stage core
def to_core(a, work, p):
    d = os.path.join(work, 'files', p['id']); shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    keep = os.path.join(d, 'keep')
    if p['lang'] == 'python':
        ion = os.path.join(d, p['base'] + '.python.st.ion')
        rc, so, se, _ = sh([a.python, '-I', '-m', 'strata_python.gen', 'py_to_strata', '--dialect', a.py_dialect,
                            p['path'], ion], 120)
        if rc != 0:
            log(work, p['id'], 'py_to_strata', so + se)
            return dict(strata='py_to_strata failed', strata_detail=(so + se).strip().splitlines()[-1:][0][:200]
                        if (so + se).strip() else '', core='')
        # pyAnalyzeLaurel reads the source next to the Ion file for locations: give it a copy.
        shutil.copy(p['path'], os.path.join(d, p['base'] + '.py'))
        cmd = [a.py_analyze, '--solver', 'z3', '--solver-timeout', '10', '--keep-all-files', keep,
               ion]
        rc, so, se, t = sh(cmd, a.timeout_strata, cwd=d)
        v, detail = python_verdict(rc, so)
    else:
        cmd = [a.strata, 'laurelAnalyze', '--solver', 'z3', '--solver-timeout', '10', '--keep-all-files', keep,
               p['path']]
        rc, so, se, t = sh(cmd, a.timeout_strata, cwd=d)
        v, detail = laurel_verdict(rc, so, None)
    log(work, p['id'], 'strata', ' '.join(cmd) + '\n' + so + se)
    cores = sorted(glob.glob(os.path.join(keep, '**', '*.1.typeCheck.core.st'), recursive=True))
    core = ''
    if cores:
        core = os.path.join(d, p['base'] + '.core.st'); shutil.copy(cores[0], core)
    return dict(strata=v, strata_detail=detail, strata_time=f'{t:.1f}', core=core)

# ---------------------------------------------------------------- stage reparse / export
def reparse(a, work, p, core, tag='reparse'):
    if not core: return {tag: ''}
    rc, so, se, _ = sh([a.strata, 'verify', '--type-check', core], 120)
    log(work, p['id'], tag, so + se)
    ok = rc == 0 and 'Program typechecked.' in so
    first = '' if ok else next((l.strip() for l in (so + se).splitlines() if re.search(r'\d+:\d+|rror', l)), '')[:200]
    return {tag: 'ok' if ok else f'fail (exit {rc})', tag + '_detail': first}

def export(a, work, p, core):
    if not core: return dict(export='')
    bpl = core[:-len('.core.st')] + '.bpl'
    rc, so, se, _ = sh([a.exporter, core, bpl], 300)
    log(work, p['id'], 'export', so + se)
    first = next((l for l in so.splitlines() if l.startswith('{')), (so + se).strip()[:200])
    return dict(export=str(rc), export_detail='' if rc == 0 else first[:200])

# ---------------------------------------------------------------- stage ult
def automizer_cmd(a, work, core):
    d = os.path.join(work, 'ult0')
    if not os.path.exists(d):
        os.makedirs(d); shutil.copytree(os.path.join(a.automizer, 'config'), os.path.join(d, 'config'))
    launcher = glob.glob(os.path.join(a.automizer, 'plugins', 'org.eclipse.equinox.launcher_*.jar'))[0]
    return ['timeout', str(a.timeout + 30), 'java', f'-Dosgi.configuration.area={d}/config/', '-Xmx4G', '-Xss4m',
            '-jar', launcher, '-data', f'{d}/data', '-tc', os.path.join(a.regdir, 'AutomizerBpl.xml'),
            '-s', os.path.join(a.regdir, 'AutomizerBpl.epf'), '--core.toolchain.timeout.in.seconds', str(a.timeout),
            '-i', core]

KINDS = [  # (pattern on the plugin's message, short name of the construct)
    (r'^application of `rec` function', 'rec function applied to non-ground arguments'),
    (r'^polymorphic function', 'polymorphic function'),
    (r'^polymorphic procedure', 'polymorphic procedure'),
    (r'^datatype `[^`]*` with type parameters', 'datatype with type parameters'),
    (r'over `[^`]*` in an axiom', 'datatype quantifier in an axiom'),
    (r'over `[^`]*` in a function body', 'datatype quantifier in a function body'),
    (r'over `[^`]*`, a type that contains a function type', 'quantifier over a type with a function type'),
    (r'^axiom after the first procedure or lemma', 'axiom after a procedure or lemma'),
    (r'strings are not supported', 'strings'),
    (r'sets are not supported', 'sets'),
    (r'sequences are not supported', 'sequences'),
    (r'function-typed values and lambdas', 'lambdas and function-typed values'),
]

def unsupported_kind(msg):
    """The plugin's rejection message -> the construct, as a short name (KINDS); else the message without names."""
    for pat, kind in KINDS:
        if re.search(pat, msg): return kind
    return re.sub(r'\s+', ' ', re.sub(r'`[^`]*`', 'X', msg)).strip()[:80]

def parse_automizer(rc, out):
    unsup = re.findall(r'UnsupportedSyntaxResult \[[^\]]*\]: Unsupported Syntax\n\s*unsupported: (.*)', out)
    if unsup:
        kinds = collections.Counter(unsupported_kind(u) for u in unsup)
        return 'UNSUPPORTED', '; '.join(f'{n}x {k}' for k, n in kinds.most_common()), unsup
    if rc == 'timeout' or 'TimeoutResult' in out or 'Timeout' in out and 'RESULT: Ultimate could not prove' in out:
        return 'TIMEOUT', '', []
    if 'ExceptionOrErrorResult' in out:
        m = re.search(r'ExceptionOrErrorResult[^\n]*\n\s*(.*)', out)
        return 'ERROR', (m.group(1) if m else '')[:200], []
    m = re.search(r'(SyntaxErrorResult|TypeErrorResult)[^\n]*\n\s*(.*)', out)
    if m: return 'SYNTAX/TYPE ERROR', m.group(2)[:200], []
    for pat, v in (('RESULT: Ultimate proved your program to be correct', 'SAFE'),
                   ('RESULT: Ultimate proved your program to be incorrect', 'UNSAFE'),
                   ('RESULT: Ultimate could not prove your program', 'UNKNOWN')):
        if pat in out:
            m = re.search(r'CounterExampleResult[^\n]*\n\s*(.*)', out) if v == 'UNSAFE' else None
            return v, (m.group(1) if m else '')[:200], []
    return f'no result (exit {rc})', '', []

def automizer(a, work, p, core, tag='ult'):
    if not core: return {tag: ''}
    env = dict(os.environ, PATH=a.automizer + os.pathsep + os.path.dirname(os.path.abspath(a.exporter)) + os.pathsep
               + os.environ['PATH'])
    rc, so, se, t = sh(automizer_cmd(a, work, core), a.timeout + 40, env=env)
    if rc == 124: rc = 'timeout'
    log(work, p['id'], tag, so + se)
    v, detail, unsup = parse_automizer(rc, so + se)
    return {tag: v, tag + '_detail': detail, tag + '_time': f'{t:.0f}', tag + '_unsupported': examples(unsup)}

def examples(unsup):
    """One example message per kind of rejection."""
    seen = {}
    for u in unsup: seen.setdefault(unsupported_kind(u), u[:300])
    return ' | '.join(seen.values())

def reparse_automizer(work, pid, tag, row):
    """--reparse: rebuild the columns of an Automizer stage from its saved log."""
    f = os.path.join(work, 'logs', f"{pid.replace('/', '__')}.{tag}.log")
    if not os.path.exists(f): return row
    out = open(f).read()
    rc = 'timeout' if row.get(tag) == 'TIMEOUT' and 'RESULT:' not in out else 0
    v, detail, unsup = parse_automizer(rc, out)
    return dict(row, **{tag: v, tag + '_detail': detail, tag + '_unsupported': examples(unsup)})

# ---------------------------------------------------------------- the pruning experiment
DECL_START = re.compile(r'^(?:inline\s+)?(function|procedure|datatype|type|const|axiom|distinct|rec|mutual|lemma|var)\b')
TOKEN = re.compile(r"\|[^|\n]*\||[A-Za-z_$][\w$#.'!@]*")

def split_decls(text):
    """Strata's printer starts every top-level declaration at column 0 with its keyword; continuation lines start
    with a space, `{`, `}`, `;` or `opaque`."""
    head, decls, cur = [], [], None
    for line in text.splitlines(keepends=True):
        if DECL_START.match(line):
            cur = [line]; decls.append(cur)
        elif cur is None:
            head.append(line)
        else:
            cur.append(line)
    return ''.join(head), [''.join(d) for d in decls]

def decl_info(d):
    kw = DECL_START.match(d).group(1)
    toks = TOKEN.findall(d)
    body = toks[1:] if toks and toks[0] == 'inline' else toks
    defs = set()
    if kw in ('function', 'procedure', 'type', 'const', 'datatype', 'lemma', 'var') and len(body) > 1:
        defs.add(body[1])
    if kw in ('datatype', 'mutual', 'rec'):
        # datatype D { C(f : T), ... }: the type, its constructors and fields; testers/selectors are D..x
        for m in re.finditer(r'^\s*datatype\s+(\S+)', d, re.M): defs.add(m.group(1).rstrip('{').strip())
        for m in re.finditer(r'^\s*([A-Za-z_$][\w$#.\']*)\s*\(', d, re.M): defs.add(m.group(1))
        for m in re.finditer(r'^\s*(?:rec\s+)?function\s+(\S+?)\s*[(<]', d, re.M): defs.add(m.group(1))
    return kw, defs, set(toks)

def prune_core(text, prelude_names):
    """Keep every declaration that is not in the front end's prelude (prelude_names: the names the Core of an empty
    program declares), and transitively what they use. An axiom is kept when it mentions a kept name (or no name
    at all); it then keeps what it mentions. Order is unchanged."""
    head, decls = split_decls(text)
    info = [decl_info(d) for d in decls]
    owner = {}
    for i, (_, defs, _) in enumerate(info):
        for n in defs: owner.setdefault(n, i)
    def owners_of(tok):
        if tok in owner: return {owner[tok]}
        if '..' in tok and tok.split('..')[0] in owner: return {owner[tok.split('..')[0]]}
        return set()
    keep = set()
    for i, (kw, defs, uses) in enumerate(info):
        if kw in ('axiom', 'distinct'): continue
        if defs and not ({norm(n) for n in defs} & prelude_names): keep.add(i)
    changed = True
    while changed:
        changed = False
        work = list(keep)
        while work:
            i = work.pop()
            for t in info[i][2]:
                for j in owners_of(t):
                    if j not in keep: keep.add(j); work.append(j)
        kept_names = {n for i in keep for n in info[i][1]}
        for i, (kw, defs, uses) in enumerate(info):
            if i in keep or kw not in ('axiom', 'distinct'): continue
            mentioned = {j for t in uses for j in owners_of(t)}
            if not mentioned or mentioned & keep:
                keep.add(i); changed = True
    out = head + ''.join(d for i, d in enumerate(decls) if i in keep)
    return out, len(decls), len(keep)

def norm(name):
    """Front ends number generated names per program (`$declHole_seqTake$pre0_1059`, `$ov228$$mul`): compare names
    with their digits blurred."""
    return re.sub(r'\d+', '0', name)

def prelude_names_of(core_text):
    return {norm(n) for _, defs, _ in map(decl_info, split_decls(core_text)[1]) for n in defs}

def pruned(a, work, p, core, prelude):
    if not core: return dict(pruned='')
    text = open(core).read()
    out, n, k = prune_core(text, prelude[p['lang']])
    pc = core[:-len('.core.st')] + '.pruned.core.st'
    open(pc, 'w').write(out)
    r = dict(pruned_decls=f'{k}/{n}')
    r.update(reparse(a, work, p, pc, 'pruned_reparse'))
    r.update(automizer(a, work, p, pc, 'pruned'))
    return r

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--program', action='append', default=[], help='LANG:FILE, LANG python or laurel')
    ap.add_argument('--list', help='file with one LANG:FILE per line')
    ap.add_argument('--empty', action='append', default=[], required=True,
                    help='LANG:FILE, an empty program of that language; its Core is the prelude for --pruned')
    ap.add_argument('--python', required=True, help='Python with strata_python installed')
    ap.add_argument('--py-dialect', required=True, help='Python.dialect.st.ion')
    ap.add_argument('--py-analyze', required=True, help="Strata-Python's strata executable (with pyAnalyzeLaurel)")
    ap.add_argument('--strata', required=True, help='Strata-CLI strata executable')
    ap.add_argument('--exporter', required=True)
    ap.add_argument('--automizer', required=True)
    ap.add_argument('--regdir', required=True)
    ap.add_argument('--work', required=True)
    ap.add_argument('--timeout', type=int, default=60, help='Automizer toolchain timeout (s)')
    ap.add_argument('--timeout-strata', type=int, default=300)
    ap.add_argument('--reparse', action='store_true',
                    help='rebuild the columns of the Automizer stages from their logs instead of rerunning them')
    a = ap.parse_args()
    specs = list(a.program)
    if a.list:
        # $VARS are expanded, e.g. $STRATA_PYTHON for a Strata-Python checkout
        specs += [os.path.expandvars(l.strip()) for l in open(a.list) if l.strip() and not l.startswith('#')]
    work = os.path.abspath(a.work); os.makedirs(work, exist_ok=True)
    def prog(spec, prefix=''):
        lang, path = spec.split(':', 1)
        name = os.path.basename(path)
        base = re.sub(r'\.(py|lr\.st)$', '', name)
        return dict(id=prefix + lang + '/' + base, lang=lang, path=os.path.abspath(path), base=base)
    progs = [prog(s) for s in specs]
    empties = [prog(s, 'empty-') for s in a.empty]

    core_fields = ['id', 'strata', 'core', 'strata_detail', 'strata_time']
    cores = stage(work, 'core', progs + empties, core_fields, lambda p: to_core(a, work, p))
    prelude = {}
    for e in empties:
        c = cores[e['id']]['core']
        if not c: sys.exit(f'no Core for the empty program {e["path"]}: {cores[e["id"]]}')
        prelude[e['lang']] = prelude_names_of(open(c).read())
    rep = stage(work, 'reparse', progs, ['id', 'reparse', 'reparse_detail'],
                lambda p: reparse(a, work, p, cores[p['id']]['core']))
    exp = stage(work, 'export', progs, ['id', 'export', 'export_detail'],
                lambda p: export(a, work, p, cores[p['id']]['core']))
    ult = stage(work, 'ult', progs, ['id', 'ult', 'ult_detail', 'ult_time', 'ult_unsupported'],
                lambda p: automizer(a, work, p, cores[p['id']]['core']))
    pru_fields = ['id', 'pruned', 'pruned_detail', 'pruned_decls', 'pruned_reparse', 'pruned_reparse_detail',
                  'pruned_time', 'pruned_unsupported']
    pru = stage(work, 'pruned', progs, pru_fields,
                lambda p: pruned(a, work, p, cores[p['id']]['core'], prelude))
    if a.reparse:
        ult = {k: reparse_automizer(work, k, 'ult', r) for k, r in ult.items()}
        pru = {k: reparse_automizer(work, k, 'pruned', r) for k, r in pru.items()}
        for name, t, f in (('ult', ult, ['id', 'ult', 'ult_detail', 'ult_time', 'ult_unsupported']),
                           ('pruned', pru, pru_fields)):
            write_csv(os.path.join(work, name + '.csv'), list(t.values()), f)
    fields = ['id', 'lang', 'strata', 'strata_detail', 'reparse', 'export', 'export_detail', 'ult', 'ult_detail',
              'pruned_decls', 'pruned_reparse', 'pruned', 'pruned_detail', 'ult_unsupported', 'pruned_unsupported']
    rows = []
    for p in progs:
        r = dict(id=p['id'], lang=p['lang'])
        for t in (cores, rep, exp, ult, pru): r.update({k: v for k, v in t[p['id']].items() if k != 'id'})
        rows.append(r)
    write_csv(os.path.join(work, 'frontends.csv'), rows, fields)
    print(f"wrote {os.path.join(work, 'frontends.csv')}", file=sys.stderr)

if __name__ == '__main__':
    main()
