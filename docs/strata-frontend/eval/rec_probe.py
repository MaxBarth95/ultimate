#!/usr/bin/env python3
"""Which programs are rejected only because of `rec` functions?

Usage: rec_probe.py <strataToBoogie> <work dir>      (after run.sh has written <work>/corpus.csv, exporter.csv)

For every program that contains `rec function` and that the exporter rejects with exit 4 (unsupported), replace its
`rec` blocks by bodyless declarations (rec_stub.py) and export again. Writes <work>/rec.csv: id, set, first feature
of the original, the stubbed program's exporter class and message, and properties of the rec functions that decide
which encoding could handle them:
  measure   int (`decreases` on an int) / structural (`@[cases]` on a datatype parameter) / none
  requires  whether a rec function has a `requires` (a partial function)
  poly      whether a rec function has type parameters
  mutual    whether a block defines more than one function
  ground    whether every application of a rec function outside the rec blocks has only literal arguments (integer
            literals, constructors of the program's datatypes applied to such): a heuristic for "bounded unrolling
            decides it", since such a term evaluates in finitely many unfoldings
"""
import csv, os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rec_stub import stub

def split_args(s, i):
    """The argument text of the application whose `(` is at s[i]."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '(': depth += 1
        elif s[j] == ')':
            depth -= 1
            if depth == 0: return s[i + 1:j]
    return s[i + 1:]

def ground(src, names):
    try:
        rest, _ = stub(src)  # the program without the rec blocks
    except ValueError:
        return '?'
    ctors = set(re.findall(r'(\w+)\s*\(', ' '.join(re.findall(r'datatype[^{]*\{([^}]*)\}', src))))
    ctors |= {'int.neg', 'bv', 'true', 'false'}
    apps = [m for n in names for m in re.finditer(r'(?<![\w.])' + re.escape(n) + r'\s*\(', rest)
            if not re.match(r'\s*function\b', rest[max(0, m.start() - 9):m.start()])]
    apps = [m for m in apps if not rest[max(0, m.start() - 9):m.start()].rstrip().endswith('function')]
    if not apps: return 'no use'
    for m in apps:
        args = split_args(rest, m.end() - 1)
        idents = set(re.findall(r'[A-Za-z_][\w.]*', args)) - ctors
        if idents: return 'no'
    return 'yes'

def props(src):
    blocks = re.findall(r'\brec\s+function\b.*?(?=\n\s*\n|\Z)', src, re.S)
    text = '\n'.join(blocks)
    names = re.findall(r'\bfunction\s+([^\s(<]+)', text)
    return dict(ground=ground(src, names),
        measure='structural' if '@[cases]' in text else 'int' if re.search(r'\bdecreases\b', text) else 'none',
        requires='yes' if re.search(r'\brequires\b', text) else 'no',
        poly='yes' if re.search(r'rec\s+function\s+[^\s(<]+\s*<', src) else 'no',
        mutual='yes' if re.search(r'\}\s*\n\s*function\b', text) else 'no')

def main():
    exe, work = sys.argv[1], sys.argv[2]
    corpus = {r['id']: r for r in csv.DictReader(open(os.path.join(work, 'corpus.csv')))}
    exp = {r['id']: r for r in csv.DictReader(open(os.path.join(work, 'exporter.csv')))}
    os.makedirs(os.path.join(work, 'rec'), exist_ok=True)
    rows = []
    for pid, p in corpus.items():
        src = open(p['path'], encoding='utf-8').read()
        if not re.search(r'\brec\s+function\b', src): continue
        e = exp[pid]
        row = dict(id=pid, set=p['set'], source=p['source'], orig_class=e['exp_class'],
                   orig_rec=('yes' if 'recursive functions are not supported' in e['exp_msg'] else 'no'),
                   orig_msg=e['exp_msg'][:200])
        row.update(props(src))
        if e['exp_class'] != 'unsupported':
            row.update(stub_class='', stub_msg='(not probed: ' + e['exp_class'] + ')'); rows.append(row); continue
        try:
            s, _ = stub(src)
        except ValueError as ex:
            row.update(stub_class='stub failed', stub_msg=str(ex)); rows.append(row); continue
        f = os.path.join(work, 'rec', pid + '.stub.core.st')
        open(f, 'w', encoding='utf-8').write(s)
        r = subprocess.run([exe, f, f[:-len('.core.st')] + '.bpl'], capture_output=True, text=True, timeout=60)
        msg = next((l for l in r.stdout.splitlines() if l.startswith('{')), '')
        cls = {0: 'exported', 1: 'parse/type error', 3: 'internal error', 4: 'unsupported'}.get(r.returncode, 'crash')
        row.update(stub_class=cls, stub_msg=msg[:200])
        rows.append(row)
    with open(os.path.join(work, 'rec.csv'), 'w', newline='') as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
    print(f'{len(rows)} programs with rec functions -> {os.path.join(work, "rec.csv")}', file=sys.stderr)

if __name__ == '__main__':
    main()
