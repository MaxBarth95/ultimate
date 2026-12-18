#!/usr/bin/env python3
"""Extract the Strata Core programs embedded in Strata's Lean test files.

Usage: extract.py <strata-checkout> <out-dir>

A program is
  * a `#strata ... #end` block whose first line (after blank lines and `//` comments) is `program Core;`, or
  * a Lean string literal (plain or raw) whose decoded text has a line starting with `program Core;`.
Programs inside Lean comments (`--`, `/- -/`, i.e. also the expected outputs in `/-- info: ... -/` blocks of
`#guard_msgs`) are not programs, and are skipped. Interpolated strings (`s!"..."`) are built from parts at run time;
they are counted but not extracted.

Writes <out-dir>/programs/<id>.core.st, one per distinct program text (whitespace at line ends ignored), and
<out-dir>/programs.csv with one row per occurrence: id, set, file, index (1-based, per file, in source order),
line, kind (block|string), def (the name of an enclosing `def NAME :=`, if the block follows one directly),
dup_of (id of the first occurrence with the same text, if any).

The set is `full` for StrataTest/Languages/Core/Examples, `coverage` for the rest of StrataTest.
The `.core.st` files (Examples/*.core.st, StrataTest/**/*.core.st) are listed by run.sh, not here.
"""
import csv, hashlib, os, re, sys

def lex(src):
    """Yield (kind, start_offset, text) for #strata blocks and string literals outside comments."""
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j + 1
        elif src.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith('/-', i): depth += 1; i += 2
                elif src.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
        elif src.startswith('#strata', i) and (i + 7 >= n or not (src[i+7].isalnum() or src[i+7] == '_')):
            m = re.compile(r'(?m)^\s*#end\b').search(src, i + 7)
            j = m.start() if m else n
            yield ('block', i, src[i+7:j])
            i = m.end() if m else n
        elif c == 'r' and re.match(r'r#*"', src[i:i+20]) and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_.'")):
            m = re.match(r'r(#*)"', src[i:])
            hashes = m.group(1)
            end = src.find('"' + hashes, i + len(m.group(0)))
            yield ('string', i, src[i+len(m.group(0)):end])
            i = end + 1 + len(hashes)
        elif c == '"':
            interp = i > 0 and src[i-1] == '!'
            j, out, depth = i + 1, [], 0
            while j < n:
                d = src[j]
                if depth == 0 and d == '"': break
                if d == '\\':
                    e = src[j+1]
                    if e == 'n': out.append('\n'); j += 2
                    elif e == 't': out.append('\t'); j += 2
                    elif e == 'r': out.append('\r'); j += 2
                    elif e in 'xu' and re.fullmatch(r'[0-9a-fA-F]+', src[j+2:j+(4 if e == 'x' else 6)]):
                        k = 4 if e == 'x' else 6
                        out.append(chr(int(src[j+2:j+k], 16))); j += k
                    elif e == '\n':
                        j += 2
                        while j < n and src[j] in ' \t\n': j += 1
                    else: out.append(e); j += 2
                    continue
                if interp and d == '{': depth += 1
                elif interp and d == '}': depth -= 1
                elif interp and depth > 0 and d == '"':
                    # a string nested in an interpolation: skip it
                    j += 1
                    while j < n and src[j] != '"':
                        j += 2 if src[j] == '\\' else 1
                out.append(d); j += 1
            yield ('istring' if interp else 'string', i, ''.join(out))
            i = j + 1
        elif c == "'" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_'.!?")):
            m = re.match(r"'(\\.[^']*|[^\\'])'", src[i:i+12])
            i += len(m.group(0)) if m else 1
        else:
            i += 1

PROG = re.compile(r'(?m)^[ \t]*program Core;')

def first_line_is_core(text):
    for line in text.split('\n'):
        s = line.strip()
        if not s or s.startswith('//'): continue
        return s.startswith('program Core;')
    return False

def norm(text):
    return '\n'.join(l.rstrip() for l in text.strip('\n').split('\n')) + '\n'

def main():
    root, out = sys.argv[1], sys.argv[2]
    os.makedirs(os.path.join(out, 'programs'), exist_ok=True)
    seen, rows, interp = {}, [], 0
    base = os.path.join(root, 'StrataTest')
    files = sorted(os.path.join(d, f) for d, _, fs in os.walk(base) for f in fs if f.endswith('.lean'))
    for path in files:
        rel = os.path.relpath(path, root)
        sset = 'full' if rel.startswith('StrataTest/Languages/Core/Examples/') else 'coverage'
        src = open(path, encoding='utf-8').read()
        idx = 0
        for kind, off, text in lex(src):
            if kind == 'block':
                if not first_line_is_core(text): continue
            else:
                if not PROG.search(text): continue
                if kind == 'istring':
                    interp += 1; continue
            idx += 1
            line = src.count('\n', 0, off) + 1
            m = re.search(r'def\s+([\w.«»]+)[^\n]*:=\s*$', src[max(0, off-300):off])
            dname = m.group(1) if (kind == 'block' and m) else ''
            t = norm(text)
            h = hashlib.sha1(t.encode()).hexdigest()[:10]
            pid = h
            dup = seen.get(h, '')
            if not dup:
                seen[h] = pid
                with open(os.path.join(out, 'programs', pid + '.core.st'), 'w', encoding='utf-8') as f:
                    f.write(t)
            rows.append(dict(id=pid, set=sset, file=rel, index=idx, line=line, kind=kind, defname=dname,
                             first='' if not dup else 'dup'))
    with open(os.path.join(out, 'programs.csv'), 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader(); w.writerows(rows)
    print(f'{len(rows)} occurrences, {len(seen)} distinct programs, {interp} interpolated strings skipped',
          file=sys.stderr)

if __name__ == '__main__':
    main()
