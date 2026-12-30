"""Second half of cvl2cfg.sh: checks that every rule was exported, collects the files and writes settings.json."""
import glob, hashlib, json, os, re, shutil, subprocess, sys

# Certora's checks of a rule, by the end of their name. "Incorrect" is the good answer to each: the end of the rule can be
# reached, and the invariant does not hold already without being assumed before the call.
VACUITY = 'rule_not_vacuous'
CHECKS = (VACUITY, 'invariant_not_trivial_postcondition')


def leaves(rules, path=()):
    """The verdicts of Certora's output.json, e.g. {'P5': {'SUCCESS': ['f()', 'g()']}, 'P6': 'SUCCESS'}, as {path: verdict}."""
    if isinstance(rules, str):
        return {path: rules}
    if isinstance(rules, list):
        return {path[:-1] + (r,): path[-1] for r in rules}
    return {p: v for k, x in rules.items() for p, v in leaves(x, path + (k,)).items()}


def verdicts(certora_dir):
    """Certora's verdicts for all rules, without its checks of the methods declared envfree, or None if there is no report."""
    reports = glob.glob(f'{glob.escape(certora_dir)}/emv-*/Reports/output.json')
    if len(reports) != 1:
        return None
    return {p: v for p, v in leaves(json.load(open(reports[0]))['rules']).items() if p[0] != 'envfreeFuncsStaticCheck'}


def names(path):
    """The names that the program of the rule [path] may have: Certora leaves out headings such as 'Induction step: ...'."""
    return {'-'.join(path[:1] + path[i:]) for i in range(1, len(path) + 1)} - ({path[0]} if len(path) > 1 else set())


def main():
    out, rc, contract, fork, solc, *options = sys.argv[1:]
    log = open(f'{out}/certora/run.log', encoding='utf-8', errors='replace').read()

    def fail(msg):
        print(f'cvl2cfg: {msg}; see {out}/certora/run.log', file=sys.stderr)
        for line in dict.fromkeys(re.findall(r'cfg-smt: .* not written.*', log)):
            print('  ' + line[:300], file=sys.stderr)
        sys.exit(1)

    rules = verdicts(f'{out}/certora')
    if not rules:
        fail(f'Certora gave no report (exit code {rc})')
    # An exported rule counts as verified. So does the check that its end can be reached, which is then a failure.
    bad = [f"{'-'.join(p)} ({v})" for p, v in rules.items() if v not in ('SUCCESS', 'SANITY_FAIL')]
    if rc != '0' or bad:
        fail(f'not all rules were exported (exit code {rc}): ' + ', '.join(bad))

    files = {}
    for f in sorted(glob.glob(f'{glob.escape(out)}/certora/emv-*/outputs/*.cfg.json')):
        name = json.load(open(f))['graphs'][0]['name']
        if files.setdefault(name, f) != f:
            fail(f'two files for {name}')
    entries, used = [], set()
    for path in rules:
        found = names(path) & set(files)
        if len(found) != 1:
            fail(f"{len(found)} files for the rule {'-'.join(path)}")
        name = found.pop()
        checks = {c: files[f'{name}-{c}'] for c in CHECKS if f'{name}-{c}' in files}
        used |= {name} | {f'{name}-{c}' for c in checks}
        entries.append({'rule': list(path), 'file': os.path.basename(files[name]),
                        'checks': {c: os.path.basename(f) for c, f in checks.items()}})
    if used != set(files) or len({e['file'] for e in entries}) != len(entries):
        fail(f'files that belong to no rule or to several: {sorted(set(files) - used)}')
    for f in files.values():
        shutil.copy(f, out)

    def output(*cmd):
        return subprocess.run(cmd, capture_output=True, text=True).stdout.strip()

    src = f'{out}/certora'
    inputs = sorted(f for f in glob.glob(f'{glob.escape(src)}/**/*', recursive=True) if f.endswith(('.sol', '.spec')) and '/emv-' not in f)
    json.dump({
        'contract': contract,
        'inputs': {os.path.relpath(f, src): hashlib.sha256(open(f, 'rb').read()).hexdigest() for f in inputs},
        'rules': entries,
        'words': 'mathematical integers',
        'unknownCalls': 'may change everything' if os.environ.get('CVL_REENTRANCY') == '1' else 'no reentrancy, callee balance unchanged',
        'certoraCommit': output('git', '-C', fork, 'rev-parse', 'HEAD'),
        'certoraChanged': bool(output('git', '-C', fork, 'status', '--porcelain', '--untracked-files=no')),
        'solc': output(solc, '--version').splitlines()[-1],
        'certoraOptions': options,
    }, open(f'{out}/settings.json', 'w'), indent=1)
    print(f'cvl2cfg: {len(rules)} rules, {len(files)} files in {out}')


if __name__ == '__main__':
    main()
