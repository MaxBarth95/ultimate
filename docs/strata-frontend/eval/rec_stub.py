#!/usr/bin/env python3
"""Replace every `rec function` block of a Strata Core program by bodyless declarations of its functions.

Usage: rec_stub.py <in.core.st> <out.core.st>     (exit 0: changed, 1: no `rec function`, 2: could not parse)

Used by rec.sh to ask: is a program rejected *only* because of its `rec` functions? If the stubbed program exports,
it is. The stub drops `@[cases]`, `decreases` and `requires`, so it is not a translation, only a probe.
A block is `rec function H1 [clauses] { body1 } [function H2 [clauses] { body2 }]... ;` (mutual recursion).
"""
import re, sys

def match_brace(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '{': depth += 1
        elif s[j] == '}':
            depth -= 1
            if depth == 0: return j
    raise ValueError('unbalanced')

HEADER = re.compile(r'function\s+([^\s(<]+)\s*(<[^>]*>)?\s*\(([^)]*)\)\s*:\s*([^\n{]*?)(?=\s*(?:\n|decreases\b|requires\b|\{))')

def stub(src):
    out, pos, changed = [], 0, False
    for m in re.finditer(r'\brec\s+function\b', src):
        if m.start() < pos: continue
        out.append(src[pos:m.start()])
        i = m.start() + len('rec ')
        decls = []
        while True:
            h = HEADER.match(src, i)
            if not h: raise ValueError(f'header at {i}')
            params = re.sub(r'@\[cases\]\s*', '', h.group(3))
            decls.append(f'function {h.group(1)}{h.group(2) or ""}({params}) : {h.group(4).strip()};')
            b = src.index('{', h.end())
            e = match_brace(src, b)
            rest = src[e + 1:]
            k = len(rest) - len(rest.lstrip())
            if rest.lstrip().startswith(';'):
                pos = e + 1 + k + 1; break
            if re.match(r'function\b', rest.lstrip()):
                i = e + 1 + k; continue
            pos = e + 1; break  # a block without `;`
        out.append('\n'.join(decls))
        changed = True
    out.append(src[pos:])
    return ''.join(out), changed

if __name__ == '__main__':
    src = open(sys.argv[1], encoding='utf-8').read()
    try:
        res, changed = stub(src)
    except ValueError as e:
        print(f'cannot stub: {e}', file=sys.stderr); sys.exit(2)
    open(sys.argv[2], 'w', encoding='utf-8').write(res)
    sys.exit(0 if changed else 1)
