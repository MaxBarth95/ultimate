#!/usr/bin/env python3
"""Cross-check StringLiterals against z3 and cvc5.

For every literal (the corpus literals of the cfg-smt exports plus a table of corner cases) it asks each solver for
the length and the code of every character of the literal as written, and whether it equals its canonical form, and
compares with what StringLiterals.decode says.

usage: crosscheck.py <classpath of Library-SMTLIB> <dir with z3 and cvc5> [export dir]
"""
import glob, json, os, re, subprocess, sys, tempfile

cp, solverdir = sys.argv[1], sys.argv[2]
exports = sys.argv[3] if len(sys.argv) > 3 else None
here = os.path.dirname(os.path.abspath(__file__))

TABLE = [r'', 'ab', 'a"b', r'\u{41}', r'\u0041', r'\u{0}', r'\u{00041}', r'\u{1f600}', r'\u{2ffff}', r'\u{2FFFF}',
         r'\u{d83d}\u{de00}', r'\u{5c}u{d800}', r'\u{5c}u0041', r'\u{10FFFF}', r'\u{30000}', r'\u{}', r'\u{41',
         r'\x', '\\', r'\\', r'\U{41}', r'\u041', r'\u00e9x', r'a\u{7f}b', r'"""', r'\u{22}', r'\u{5c}', r'\u{7e}~']

def corpus():
    lits = set()
    if not exports:
        return lits
    for f in glob.glob(exports + '/*.cfg.json'):
        try:
            t = open(f, encoding='utf-8').read()
        except OSError:
            continue
        if '"' not in t:
            continue
        j = json.loads(t)
        texts = list(j.get('declarations', []))
        for g in j['graphs']:
            texts += [v['sort'] for v in g['variables']] + g['axioms']
            for e in g['edges']:
                if 'assume' in e: texts.append(e['assume'])
                if 'assign' in e: texts.append(e['assign']['term'])
        for t in texts:
            for m in re.findall(r'"((?:[^"]|"")*)"', t):
                lits.add(m.replace('""', '"'))
    return lits

lits = sorted(set(TABLE) | corpus())
assert all('\n' not in l for l in lits)
tmp = tempfile.mkdtemp()
subprocess.run(['javac', '-d', tmp, '-cp', cp, os.path.join(here, 'DecodeLiterals.java')], check=True)
out = subprocess.run(['java', '-cp', tmp + ':' + cp, 'DecodeLiterals'], input='\n'.join(lits) + '\n',
                     capture_output=True, text=True, check=True).stdout.splitlines()
decoded = {}
for line in out:
    status, text, canon, rest = (line.split('\t') + [''])[:4]
    assert status == 'OK', line
    decoded[text] = (canon, [int(x) for x in rest.split(',')] if rest else [])

def q(s):
    return '"' + s.replace('"', '""') + '"'

def script(text, canon, n):
    lines = ['(set-logic ALL)', '(set-option :produce-models true)', '(check-sat)',
             f'(get-value ((str.len {q(text)})))']
    lines += [f'(get-value ((str.to_code (str.at {q(text)} {i}))))' for i in range(n)]
    lines += [f'(assert (not (= {q(text)} {q(canon)})))', '(check-sat)']
    return '\n'.join(lines) + '\n'

solvers = {'z3': [os.path.join(solverdir, 'z3'), '-smt2', '-in'],
           'cvc5': [os.path.join(solverdir, 'cvc5'), '--lang', 'smt2', '--incremental']}
bad = 0
for text in lits:
    canon, cps = decoded[text]
    for name, cmd in solvers.items():
        r = subprocess.run(cmd, input=script(text, canon, len(cps)), capture_output=True, text=True)
        vals = [int(v) for v in re.findall(r'\)\s+(\d+)\)\)', r.stdout)]
        sats = re.findall(r'^(sat|unsat|unknown)$', r.stdout, re.M)
        ok = sats == ['sat', 'unsat'] and vals == [len(cps)] + cps
        if not ok:
            bad += 1
            print(f'MISMATCH {name} literal {q(text)} canonical {q(canon)} decoder {cps} solver {vals} {sats}'
                  f' {r.stdout.strip()[:300]} {r.stderr.strip()[:200]}')
print(f'{len(lits)} literals, {len(solvers)} solvers, {bad} mismatches')
sys.exit(1 if bad else 0)
