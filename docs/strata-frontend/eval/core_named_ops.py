#!/usr/bin/env python3
"""Rewrite Strata Core printed before Strata's 3 August 2026 change "Core: type-specific named operators" (4965dccb3)
into the syntax of the Strata our exporter reads (f4cb7326). Used for jverify, whose Strata (24b8f04e) predates it.

Usage: core_named_ops.py IN.core.st OUT.core.st

Old Core writes integer arithmetic and comparisons infix and polymorphic (`a + b`, `x >= -128`, `a div b`); new Core
writes them as type-specific functions (`int.add(a, b)`, `int.ge(x, int.neg(128))`, `int.div(a, b)`). Only these
operators differ in the programs jverify writes; everything else (`==`, `!=`, `&&`, `||`, `==>`, `!`, `if then else`,
maps, labels, `exit`) is the same in both.

The rewrite assumes integer operands: jverify models Java's integer types as `int` with range constraints and has no
floating point. A wrong assumption does not go unnoticed: the result is type-checked by Strata before use
(`strata verify --type-check`), and `int.add` on a real or a bitvector does not type-check.

Old printing (Grammar.lean at 24b8f04e): `*`, `div`, `mod`, `/`, `%`, `/t`, `%t` at precedence 30, `+`, `-` at 25, all left
associative; `<`, `<=`, `>`, `>=` at 15; unary `-a` printed without a space; binary operators with a space on each side.
Type parameters (`f<T>`) are printed without spaces, so `<`/`>` count as comparisons only with a space on each side.
Operators are rewritten from the highest precedence level down, and within one level from the left, each time
replacing `A op B` (A and B atoms: a literal, a name with its call arguments and map indexings, or a parenthesised
group) by `int.op(A, B)`, which is an atom again. That matches the old grammar's grouping.
Anything else that does not fit (an operator whose operands are not atoms) is left as it is, so the type check fails.

Two things the old printer writes that its own parser does not read back are not operators: a label that is a keyword
(`[requires]:`), which is quoted here (`[|requires|]:`), and the constant map, printed as a call `const(v)` with the
warning "Unsupported construct in handleUnaryOps" in the file. That one is left as it is: `mapConst<K>(v)` needs the key
type, which the text does not give.
"""
import re, sys

TOKEN = re.compile(r'\s*(\[\|.*?\|\]|"(?:[^"\\]|\\.)*"|<==>|==>|==|!=|<=|>=|&&|\|\||:=|->|/t(?![\w$])|%t(?![\w$])|[A-Za-z_$][\w$#.\'!?@]*|\d+(?:\.\d+)?|.)',
                   re.S)
LEVELS = [{'*': 'mul', 'div': 'div', 'mod': 'mod', '/': 'safeDiv', '%': 'safeMod', '/t': 'safeDivT', '%t': 'safeModT'},
          {'+': 'add', '-': 'sub'},
          {'<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge'}]
OPEN, CLOSE = {'(': ')', '[': ']', '{': '}'}, {')': '(', ']': '[', '}': '{'}
KEYWORDS = {'if', 'then', 'else', 'forall', 'exists', 'var', 'assert', 'assume', 'requires', 'ensures', 'free',
            'return', 'while', 'invariant', 'call', 'havoc', 'exit', 'procedure', 'function', 'axiom', 'const', 'out',
            'spec', 'modifies', 'datatype', 'type', 'program', 'true', 'false', 'decreases', 'in', 'inout', 'cover'}

class Tok:
    def __init__(self, ws, text, atom=False):
        self.ws, self.text, self.atom = ws, text, atom
    def __repr__(self): return repr(self.text)

def tokenize(src):
    toks, pos = [], 0
    while pos < len(src):
        m = TOKEN.match(src, pos)
        if not m or m.end() == pos: break
        ws = src[pos:m.start(1)]
        toks.append(Tok(ws, m.group(1))); pos = m.end()
    trailing = src[pos:]
    return toks, trailing

def is_name(t):
    return t.atom or (re.match(r'[A-Za-z_$]', t.text) and t.text not in KEYWORDS) or t.text in ('true', 'false')

def is_lit(t): return re.match(r'\d', t.text) is not None

def match_fwd(toks, i):
    """Index of the bracket closing toks[i]."""
    depth = 0
    for j in range(i, len(toks)):
        if toks[j].text in OPEN: depth += 1
        elif toks[j].text in CLOSE:
            depth -= 1
            if depth == 0: return j
    return None

def match_bwd(toks, i):
    depth = 0
    for j in range(i, -1, -1):
        if toks[j].text in CLOSE: depth += 1
        elif toks[j].text in OPEN:
            depth -= 1
            if depth == 0: return j
    return None

def unary_minus_at(toks, i):
    """toks[i] is `-` printed as unary: no space after it, and not preceded by an operand."""
    if toks[i].text != '-' or i + 1 >= len(toks) or toks[i + 1].ws: return False
    if i == 0: return True
    p = toks[i - 1]
    return not (is_name(p) or is_lit(p) or p.text in (')', ']'))

def atom_end(toks, i):
    """End (exclusive) of the atom starting at i, or None."""
    if i >= len(toks): return None
    if unary_minus_at(toks, i):
        return atom_end(toks, i + 1)
    t = toks[i]
    if t.text == '(':
        j = match_fwd(toks, i)
        if j is None: return None
        k = j + 1
    elif is_name(t) or is_lit(t):
        k = i + 1
        if is_name(t) and k < len(toks) and toks[k].text == '(' and not toks[k].ws:
            j = match_fwd(toks, k)
            if j is None: return None
            k = j + 1
    else:
        return None
    while k < len(toks) and toks[k].text == '[' and not toks[k].ws:
        j = match_fwd(toks, k)
        if j is None: return None
        k = j + 1
    return k

def atom_start(toks, j):
    """Start of the atom ending at j (inclusive), or None."""
    k = j
    while k >= 0 and toks[k].text == ']':
        o = match_bwd(toks, k)
        if o is None: return None
        k = o - 1
        if toks[o].ws: return None
    if k < 0: return None
    t = toks[k]
    if t.text == ')':
        o = match_bwd(toks, k)
        if o is None: return None
        s = o
        if o > 0 and not toks[o].ws and is_name(toks[o - 1]): s = o - 1
    elif is_name(t) or is_lit(t):
        s = k
    else:
        return None
    if s > 0 and unary_minus_at(toks, s - 1): s -= 1
    return s

def text_of(toks):
    return ''.join(t.ws + t.text for t in toks).strip()

def convert_unary(toks):
    """`-a` -> `int.neg(a)`, innermost first."""
    changed = True
    while changed:
        changed = False
        for i in range(len(toks) - 1, -1, -1):
            if unary_minus_at(toks, i):
                e = atom_end(toks, i + 1)
                if e is None: continue
                inner = text_of(toks[i + 1:e])
                toks[i:e] = [Tok(toks[i].ws, f'int.neg({inner})', atom=True)]
                changed = True
                break
    return toks

def convert_binary(toks):
    for level in LEVELS:
        i = 0
        while i < len(toks):
            t = toks[i]
            if t.text in level and t.ws and i + 1 < len(toks) and toks[i + 1].ws:
                s = atom_start(toks, i - 1)
                e = atom_end(toks, i + 1)
                if s is not None and e is not None:
                    # The operands may contain groups with operators of lower levels: convert them first.
                    a, b = text_of(convert_binary(toks[s:i])), text_of(convert_binary(toks[i + 1:e]))
                    toks[s:e] = [Tok(toks[s].ws, f'int.{level[t.text]}({a}, {b})', atom=True)]
                    i = s
                    continue
            i += 1
    return toks

def convert(src):
    # Int.DivT(a, b) / Int.ModT(a, b) became int.divT / int.modT
    src = src.replace('Int.DivT(', 'int.divT(').replace('Int.ModT(', 'int.modT(')
    # The old printer writes a label that is a keyword bare (`requires [requires]: ...`), which neither version reads
    # back; quote it as the new printer does.
    src = re.sub(r'\[(' + '|'.join(sorted(KEYWORDS)) + r')\]:', r'[|\1|]:', src)
    toks, trailing = tokenize(src)
    toks = convert_unary(toks)
    toks = convert_binary(toks)
    return ''.join(t.ws + t.text for t in toks) + trailing

if __name__ == '__main__':
    if len(sys.argv) != 3: sys.exit(__doc__)
    with open(sys.argv[1]) as f: src = f.read()
    with open(sys.argv[2], 'w') as f: f.write(convert(src))
