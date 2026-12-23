#!/usr/bin/env python3
"""Replays the values of Ultimate's counterexamples for the unsafe examples in trunk/examples/programs/strings.

For each <name>-unsafe.log in the log directory: the failing line and the values at the last VAL line of the
counterexample are read; the failing assertion is found by its line among the assertions of the .bpl file. The query
is vc.py's encoding of the steps before that assertion, the values as equalities, and the negated assertion: z3 must
answer sat, i.e. the values can violate the assertion. The values force the violation if, in addition, the query with
the assertion itself is unsat (reported, not required: a counterexample need not show every variable).

usage: replay.py <dir with z3 and cvc5> <log dir> <examples dir>
"""
import os, re, sys

import vc


def parse_values(text):
    """name=value pairs of a VAL line; a string value is SMT-LIB 2.6 text between quotes, a quote written twice"""
    values = {}
    i = 0
    while i < len(text):
        m = re.compile(r'\s*([A-Za-z_][A-Za-z0-9_.!~]*)=').match(text, i)
        if not m:
            raise ValueError(f'cannot read values at {text[i:]!r}')
        name = m.group(1)
        i = m.end()
        if text[i] == '"':
            j = i + 1
            while True:
                if text[j] == '"' and j + 1 < len(text) and text[j + 1] == '"':
                    j += 2
                elif text[j] == '"':
                    break
                else:
                    j += 1
            values[name] = text[i:j + 1]
            i = j + 1
        else:
            m = re.compile(r'(-?[0-9]+|true|false)').match(text, i)
            if not m:
                raise ValueError(f'cannot read the value of {name} at {text[i:]!r}')
            v = m.group(1)
            values[name] = f'(- {v[1:]})' if v.startswith('-') else v
            i = m.end()
        if i < len(text):
            if text[i] != ',':
                raise ValueError(f'expected a comma at {text[i:]!r}')
            i += 1
    return values


def counterexample(log):
    lines = open(log, encoding='utf-8').read().split('\n')
    start = next(k for k, l in enumerate(lines) if 'CounterExampleResult [Line: ' in l)
    line = int(re.search(r'\[Line: ([0-9]+)\]', lines[start]).group(1))
    values = {}
    for l in lines[start + 1:]:
        if l.startswith('  - ') or l.startswith('RESULT'):
            break
        m = re.match(r'\s*VAL\s+\[(.*)\]\s*$', l)
        if m:
            values = parse_values(m.group(1))
    return line, values


def declared(decls):
    return {re.match(r'\(declare-fun (\S+)', d).group(1) for d in decls}


def main():
    vc.configure(sys.argv[1])
    z3 = {'z3': vc.SOLVERS['z3']}
    vc.SOLVERS.clear()
    vc.SOLVERS.update(z3)
    logdir, exdir = sys.argv[2], sys.argv[3]
    bad = 0
    for name in sorted(n for n in vc.PROGRAMS if n.endswith('-unsafe')) + ['StringLoop-unsafe']:
        log = os.path.join(logdir, name + '.log')
        line, values = counterexample(log)
        if name == 'StringLoop-unsafe':
            decls = vc.LOOP
            premises = [vc.INV, '(not (< i n))']
            claim = '(not (= (str.len s) 3))'
        else:
            decls, steps = vc.PROGRAMS[name]
            src = open(os.path.join(exdir, name + '.bpl'), encoding='utf-8').read().split('\n')
            assert_lines = [k + 1 for k, l in enumerate(src) if l.strip().startswith('assert ')]
            index = assert_lines.index(line)
            premises, seen = [], 0
            for kind, term in steps:
                if kind == 'assert':
                    if seen == index:
                        claim = term
                        break
                    seen += 1
                premises.append(term)
        names = declared(decls)
        pins = [f'(= {n} {v})' for n, v in values.items() if n in names]
        unknown = sorted(set(values) - names)
        body = ''.join(d + '\n' for d in decls) + ''.join(f'(assert {p})\n' for p in premises + pins)
        violates = vc.run(name, body + f'(assert (not {claim}))\n')['z3']
        forced = vc.run(name, body + f'(assert {claim})\n')['z3'] == 'unsat'
        ok = violates == 'sat'
        bad += not ok
        print(f'{name:24} line {line:3} {"OK" if ok else "FAIL"} violation {violates:5} '
              f'{"forced" if forced else "not forced"} values {values}' + (f' not in encoding {unknown}' if unknown
                                                                           else ''), flush=True)
    print('all counterexamples replay' if not bad else f'{bad} counterexamples do NOT replay')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
