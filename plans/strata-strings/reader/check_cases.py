#!/usr/bin/env python3
"""check_cases.py <solver dir> <case dir>: decides each property of the hand-written cases with z3 and cvc5.

For each error location, (not P) after the steps is asserted; unsat means P holds. A case named -safe must be unsat
for every property, -unsafe sat for some, -unknown has no expected answer, -syntax is skipped.
"""
import glob, json, os, subprocess, sys

SOLVERS = {'z3': ['z3', '-smt2', '-in', '-t:20000'], 'cvc5': ['cvc5', '--lang', 'smt2', '--tlimit-per=20000']}


def queries(d):
    g = d['graphs'][0]
    head = ['(set-logic ALL)'] + d['declarations'] + [f'(declare-const {v["name"]} {v["sort"]})' for v in g['variables']]
    head += [f'(assert {a})' for a in g['axioms']]
    steps = [e['assume'] for e in g['edges'] if not e['to'].startswith('error')]
    for e in g['edges']:
        if e['to'].startswith('error'):
            yield e['to'], '\n'.join(head + [f'(assert {s})' for s in steps] + [f'(assert {e["assume"]})', '(check-sat)'])


def main():
    solver_dir, case_dir = sys.argv[1], sys.argv[2]
    bad = 0
    for path in sorted(glob.glob(os.path.join(case_dir, '*.cfg.json'))):
        name = os.path.basename(path)[:-len('.cfg.json')]
        if name.endswith('-syntax'):
            continue
        d = json.load(open(path, encoding='utf-8'))
        answers = {}
        for loc, q in queries(d):
            for s, cmd in SOLVERS.items():
                out = subprocess.run([os.path.join(solver_dir, cmd[0])] + cmd[1:], input=q, capture_output=True,
                                     text=True).stdout.strip().splitlines()
                answers.setdefault(loc, []).append(f'{s}={out[-1] if out else "?"}')
        results = [[a.split('=', 1)[1] for a in v] for v in answers.values()]
        disagree = any('sat' in r and 'unsat' in r for r in results)
        if name.endswith('-safe'):
            # every property proved by some solver, refuted by none
            ok = all('unsat' in r for r in results) and not any('sat' in r for r in results)
        elif name.endswith('-unsafe'):
            # some property refuted, no solver disagreeing
            ok = any('sat' in r for r in results) and not disagree
        else:
            ok = not disagree
        bad += not ok
        print(f'{name:22} {"ok " if ok else "BAD"} {answers}')
    print('all as expected' if bad == 0 else f'{bad} NOT as expected')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
