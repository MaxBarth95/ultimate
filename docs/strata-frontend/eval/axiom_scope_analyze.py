#!/usr/bin/env python3
"""axiom_scope_analyze.py <file.bpl>...: for each exported Boogie file, the number of Strata axioms after the first
procedure, after the first procedure with a body (the ones StrataAxiomScope guards), the first procedure with a body,
and calls from an earlier procedure to a later body across such an axiom (which the plugin rejects). A heuristic over
the exporter's layout: each top-level declaration starts at column 0. (AXIOM-SCOPE.md)"""
import sys, re, glob, os, collections
# Top-level declarations start at column 0 in the exporter's output.
DECL = re.compile(r'^(type|const|function|axiom|procedure|implementation|var)\b')
def decls(text):
    cur = None
    for line in text.split('\n'):
        if DECL.match(line):
            if cur: yield cur
            cur = [line]
        elif cur is not None:
            cur.append(line)
    if cur: yield cur
def analyze(path):
    text = open(path).read()
    ds = list(decls(text))
    procs = []  # (index, name, hasBody, body, kind)
    for i, d in enumerate(ds):
        h = d[0]
        if h.startswith('procedure'):
            m = re.match(r'procedure\s+(?:\{[^}]*\}\s*)*([^\s(<]+)', h)
            body = '\n'.join(d)
            procs.append((i, m.group(1), '{' in body[body.find(')'):] and not body.rstrip().endswith(';') or bool(re.search(r'^\{', body, re.M)), body))
    first_body = None
    for i, n, hb, b in procs:
        if hb: first_body = (i, n); break
    late = []
    for i, d in enumerate(ds):
        h = d[0]
        if h.startswith('axiom') and ('{:strata_axiom}' in h or '{:strata_distinct}' in h):
            if first_body and i > first_body[0]:
                late.append(i)
    any_after_proc = []
    first_proc = procs[0][0] if procs else None
    for i, d in enumerate(ds):
        h = d[0]
        if h.startswith('axiom') and ('{:strata_axiom}' in h or '{:strata_distinct}' in h) and first_proc is not None and i > first_proc:
            any_after_proc.append(i)
    # call graph among procedures with bodies
    body_procs = {n: (i, b) for i, n, hb, b in procs if hb}
    calls = {n: set(re.findall(r'\bcall\s+(?:[^;]*?:=\s*)?([^\s(]+)\s*\(', b)) for n, (i, b) in body_procs.items()}
    def reach(n):
        seen = set(); st = [n]
        while st:
            x = st.pop()
            for y in calls.get(x, ()):
                if y in body_procs and y not in seen:
                    seen.add(y); st.append(y)
        return seen
    crossing = []
    for a in late:
        for n, (i, b) in body_procs.items():
            if i < a:
                for y in reach(n):
                    if body_procs[y][0] > a:
                        crossing.append((n, y, a))
    before = [n for n, (i, b) in body_procs.items() if late and i < late[-1]]
    return dict(n_after_proc=len(any_after_proc), n_late=len(late), first_body=first_body[1] if first_body else None,
                crossing=sorted(set((c[0], c[1]) for c in crossing)), before=before)
for p in sorted(sys.argv[1:]):
    r = analyze(p)
    print(os.path.basename(p), r['n_after_proc'], r['n_late'], r['first_body'], 'CROSS' if r['crossing'] else '-', r['crossing'][:3], 'earlier-body:', ' '.join(sorted(r['before']))[:300])
