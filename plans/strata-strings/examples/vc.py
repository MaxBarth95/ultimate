#!/usr/bin/env python3
"""Expected verdicts of trunk/examples/programs/strings, checked with z3 and cvc5 directly.

Each program is written here by hand as SMT-LIB: declarations, then its assumptions and assertions in order, with
assignments as equalities of fresh constants (SSA). For every assertion the query is: the assumptions and assertions
before it, and the negation of the assertion. The program is safe iff every query is unsat; it is unsafe iff some
query is sat. The loop is checked with an inductive invariant (safe) and a path through three iterations (unsafe).

A query without answer within QUERY_SECONDS is inconclusive.

usage: vc.py <dir with z3 and cvc5> [program names, default all]
"""
import os, re, subprocess, sys

# a query without answer in this time counts as inconclusive, never as a verdict
QUERY_SECONDS = 60
SOLVERS = {}


def configure(solverdir):
    SOLVERS['z3'] = [os.path.join(solverdir, 'z3'), '-smt2', '-in']
    SOLVERS['cvc5'] = [os.path.join(solverdir, 'cvc5'), '--lang', 'smt2', '--strings-exp']

CONCAT = ['(declare-fun s () String)', '(declare-fun t () String)', '(declare-fun i () Int)']
CONCAT_STEPS = [('assume', '(and (<= 10 i) (< i 100))'), ('assume', '(= s (str.from_int i))'),
                ('assume', '(= t (str.++ s s))'), ('assert', '(= (str.len t) 4)'),
                ('assert', '(= (str.to_int s) i)')]

SEARCH = ['(declare-fun s () String)', '(declare-fun p () String)']
SEARCH_STEPS = [('assume', '(>= (str.len s) 3)'), ('assume', '(= p (str.substr s 0 2))'),
                ('assert', '(str.prefixof p s)'), ('assert', '(= (str.len (str.at s 2)) 1)'),
                ('assert', '(str.contains s (str.at s 2))'), ('assert', '(= (str.indexof s p 0) 0)')]

CODE = ['(declare-fun c () String)', '(declare-fun s () String)', '(declare-fun t () String)',
        '(declare-fun k () Int)']
CODE_REST = [('assume', '(= c (str.from_code k))'), ('assert', '(str.is_digit c)'),
             ('assert', '(= (str.to_code c) k)'), ('assume', '(= s (str.++ c (str.from_code 97)))'),
             ('assume', '(= t (str.replace_all (str.++ s s) c (str.from_code 98)))'), ('assert', '(= (str.len t) 4)'),
             ('assert', '(not (str.contains t c))'),
             ('assert', '(= (str.replace s c (str.from_code (- 1))) (str.from_code 97))')]

ORDER = ['(declare-fun a () String)', '(declare-fun b () String)']
ORDER_STEPS = [('assume', '(str.< a b)'), ('assert', '(str.<= a b)'), ('assert', '(not (= a b))'),
               ('assert', '(not (str.< b a))')]

REGEX = ['(declare-fun s () String)', '(declare-fun digit () RegLan)']
REGEX_STEPS = [('assume', '(= digit (re.range (str.from_code 48) (str.from_code 57)))'),
               ('assume', '(str.in_re s (re.+ digit))'), ('assert', '(>= (str.len s) 1)'),
               ('assert', '(str.is_digit (str.at s 0))'),
               ('assert', '(str.in_re s (re.* (re.union digit (str.to_re (str.from_code 97)))))'),
               ('assert', '(not (str.in_re s (re.comp (re.* digit))))'),
               ('assert', '(str.in_re (str.++ (str.from_code 45) s) '
                          '(re.++ (re.opt (str.to_re (str.from_code 45))) (re.+ digit)))')]

AXIOM = ['(declare-fun s () String)', '(declare-fun a () (Array Int String))', '(declare-fun a1 () (Array Int String))',
         '(declare-fun weight (String) Int)']
AXIOM_STEPS = [('assume', '(forall ((x String)) (>= (weight x) (str.len x)))'), ('assume', '(= (str.len s) 5)'),
               ('assert', '(>= (weight s) 5)'), ('assume', '(= a1 (store a 0 (str.++ s (str.from_code 97))))')]

# loop: s := ""; i := 0; while (i < n) { s := s ++ "a"; i := i + 1; }, invariant len(s) = i and i <= n
LOOP = ['(declare-fun s () String)', '(declare-fun i () Int)', '(declare-fun n () Int)']
INV = '(and (= (str.len s) i) (<= i n))'
INV_NEXT = '(and (= (str.len (str.++ s (str.from_code 97))) (+ i 1)) (<= (+ i 1) n))'
LOOP_SAFE = [  # each is (premises, claim) and must be valid
    (['(>= n 0)', '(= s (str.from_code (- 1)))', '(= i 0)'], INV),
    ([INV, '(< i n)'], INV_NEXT),
    ([INV, '(not (< i n))'], '(= (str.len s) n)')]
LOOP_UNSAFE_PATH = ['(= n 3)', '(= (str.len (str.++ (str.from_code (- 1)) (str.from_code 97) (str.from_code 97) '
                    '(str.from_code 97))) 3)']

# StringRegex with the RegLan variable digit replaced by its value
DIGIT = '(re.range (str.from_code 48) (str.from_code 57))'
REGEX_INLINE = ['(declare-fun s () String)']
REGEX_INLINE_STEPS = [(kind, re.sub(r'(?<![\w.])digit(?![\w.])', DIGIT, term)) for kind, term in REGEX_STEPS[1:]]

VALUES = ['(declare-fun s () String)', '(declare-fun t () String)']
VALUES_STEPS = [('assume', '(= s (str.++ (str.++ (str.from_code 34) (str.from_code 92)) '
                           '(str.++ (str.from_code 233) (str.from_code 128512))))'),
                ('assume', '(= (str.len t) 1)')]

PROGRAMS = {
    'StringConcat-safe': (CONCAT, CONCAT_STEPS + [('assert', '(= (str.to_int t) (* 101 i))')]),
    'StringConcat-unsafe': (CONCAT, CONCAT_STEPS + [('assert', '(= (str.to_int t) (* 100 i))')]),
    'StringSearch-safe': (SEARCH, SEARCH_STEPS + [('assert', '(str.suffixof (str.substr s 1 (- (str.len s) 1)) s)')]),
    'StringSearch-unsafe': (SEARCH, SEARCH_STEPS + [('assert', '(= (str.indexof s (str.at s 1) 0) 1)')]),
    'StringCode-safe': (CODE, [('assume', '(and (<= 48 k) (<= k 57))')] + CODE_REST),
    'StringCode-unsafe': (CODE, [('assume', '(and (<= 47 k) (<= k 57))')] + CODE_REST),
    'StringOrder-safe': (ORDER, ORDER_STEPS + [('assert', '(str.<= a (str.++ a b))')]),
    'StringOrder-unsafe': (ORDER, ORDER_STEPS + [('assert', '(str.< (str.++ a (str.from_code 97)) b)')]),
    'StringRegex-safe': (REGEX, REGEX_STEPS + [('assume', '(<= (str.len s) 3)'),
                                               ('assert', '(str.in_re s ((_ re.loop 1 3) digit))')]),
    'StringRegex-unsafe': (REGEX, REGEX_STEPS + [('assume', '(<= (str.len s) 4)'),
                                                 ('assert', '(str.in_re s ((_ re.loop 1 3) digit))')]),
    'StringRegexInline-safe': (REGEX_INLINE, REGEX_INLINE_STEPS + [
        ('assume', '(<= (str.len s) 3)'), ('assert', f'(str.in_re s ((_ re.loop 1 3) {DIGIT}))')]),
    'StringRegexInline-unsafe': (REGEX_INLINE, REGEX_INLINE_STEPS + [
        ('assume', '(<= (str.len s) 4)'), ('assert', f'(str.in_re s ((_ re.loop 1 3) {DIGIT}))')]),
    'StringValues-safe': (VALUES, VALUES_STEPS + [('assert', '(= (str.len (str.++ s t)) 5)')]),
    'StringValues-unsafe': (VALUES, VALUES_STEPS + [('assert', '(not (= (str.len (str.++ s t)) 5))')]),
    'StringAxiom-safe': (AXIOM, AXIOM_STEPS + [('assert', '(>= (weight (select a1 0)) 6)')]),
    'StringAxiom-unsafe': (AXIOM, AXIOM_STEPS + [('assert', '(>= (weight (select a1 0)) 7)')]),
}


def run(name, query):
    answers = {}
    for solver, cmd in SOLVERS.items():
        try:
            r = subprocess.run(cmd, input='(set-logic ALL)\n' + query + '(check-sat)\n', capture_output=True,
                               text=True, timeout=QUERY_SECONDS)
        except subprocess.TimeoutExpired:
            answers[solver] = 'timeout'
            continue
        answers[solver] = (r.stdout.strip().splitlines() or ['<none>'])[-1] + (' ' + r.stderr.strip()[:80]
                                                                               if r.stderr.strip() else '')
    return answers


def verdict(answers_per_query):
    """safe if every query is unsat in some solver and sat in none, unsafe if some query is sat in some solver and
    unsat in none, otherwise inconclusive"""
    sat = [q for q in answers_per_query if 'sat' in q.values() and 'unsat' not in q.values()]
    unsat = [q for q in answers_per_query if 'unsat' in q.values() and 'sat' not in q.values()]
    conflict = [q for q in answers_per_query if 'sat' in q.values() and 'unsat' in q.values()]
    if conflict:
        return 'SOLVERS DISAGREE'
    if sat:
        return 'Unsafe'
    if len(unsat) == len(answers_per_query):
        return 'Safe'
    return 'inconclusive'


def main():
    configure(sys.argv[1])
    only = set(sys.argv[2:])
    bad = 0
    for name, (decls, steps) in PROGRAMS.items():
        if only and name not in only:
            continue
        queries = []
        premises = []
        for kind, term in steps:
            if kind == 'assert':
                body = ''.join(d + '\n' for d in decls) + ''.join(f'(assert {p})\n' for p in premises)
                queries.append(run(name, body + f'(assert (not {term}))\n'))
            premises.append(term)
        v = verdict(queries)
        expected = 'Safe' if name.endswith('-safe') else 'Unsafe'
        bad += v != expected
        print(flush=True, *[f'{name:22} {v:10} expected {expected:7} ' + ' '.join(f'{q["z3"]}/{q["cvc5"]}' for q in queries)])

    loop = []
    for premises, claim in (LOOP_SAFE if not only or 'StringLoop-safe' in only else []):
        body = ''.join(d + '\n' for d in LOOP) + ''.join(f'(assert {p})\n' for p in premises)
        loop.append(run('loop', body + f'(assert (not {claim}))\n'))
    v = verdict(loop) if loop else 'Safe'
    bad += v != 'Safe'
    if loop:
        print(f'{"StringLoop-safe":22} {v:10} expected Safe    ' + ' '.join(f'{q["z3"]}/{q["cvc5"]}' for q in loop))
    if not only or 'StringLoop-unsafe' in only:
        path = run('loop', ''.join(d + '\n' for d in LOOP) + ''.join(f'(assert {p})\n' for p in LOOP_UNSAFE_PATH))
        v = verdict([path])
        bad += v != 'Unsafe'
        print(f'{"StringLoop-unsafe":22} {v:10} expected Unsafe  {path["z3"]}/{path["cvc5"]} (path with n = 3 reaches the '
              'assertion with len(s) = 3)')
    print('all as expected' if not bad else f'{bad} NOT as expected')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
