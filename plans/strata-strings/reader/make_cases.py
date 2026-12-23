#!/usr/bin/env python3
"""Writes the hand-written cfg-smt files of plan step 9 into the directory given as argument.

Each file is one graph that asserts a property P: an edge from the initial location to an error location assumes
(not P), after optional steps. The name ends in -safe if P holds, -unsafe if not, -unknown if Ultimate cannot decide
it (a satisfiable membership in a free RegLan), -syntax if the reader must reject it as malformed.
"""
import json, os, sys

CASES = {
    # "" inside a literal is one quote: "a""b" has length 3
    'quote-safe': ([], [], ['(= (str.len "a""b") 3)']),
    'quote-unsafe': ([], [], ['(= (str.len "a""b") 4)']),
    # (_ char #x41) is "A"
    'char-safe': ([], [], ['(= (_ char #x41) "A")']),
    'char-unsafe': ([], [], ['(= (_ char #x42) "A")']),
    'charastral-safe': ([], [], ['(= (_ char #x1F600) "\\u{1f600}")', '(= (str.len (_ char #x1F600)) 1)']),
    # (_ char H) needs a hexadecimal H with 1 to 5 digits, at most #x2FFFF
    'charbig-syntax': ([], [], ['(= (_ char #x30000) "A")']),
    'chardecimal-syntax': ([], [], ['(= (_ char 65) "A")']),
    # re.diff: a* without "a"
    'rediff-safe': ([], [], ['(not (str.in_re "a" (re.diff (re.* (str.to_re "a")) (str.to_re "a"))))']),
    'rediff-unsafe': ([], [], ['(not (str.in_re "aa" (re.diff (re.* (str.to_re "a")) (str.to_re "a"))))']),
    # (_ re.^ 3) is three times
    'repow-safe': ([], [], ['(str.in_re "aaa" ((_ re.^ 3) (str.to_re "a")))']),
    'repow-unsafe': ([], [], ['(str.in_re "aa" ((_ re.^ 3) (str.to_re "a")))']),
    # functions the corpus lacks, over a variable x
    'functions-safe': ([('x', 'String')], ['(= x "a1b1")'], [
        '(= (str.replace_all x "1" "2") "a2b2")', '(str.is_digit (str.at x 1))', '(str.< "a" x)',
        '(str.in_re x (re.++ (str.to_re "a") (re.opt (re.range "0" "9")) (re.* re.allchar)))']),
    'functions-unsafe': ([('x', 'String')], ['(= x "a1b1")'], ['(= (str.replace_all x "1" "2") "a2b1")']),
    # a RegLan variable: z3 decides this by congruence after cvc5 rejects it
    'reglanvar-safe': ([('x', 'String'), ('r', 'RegLan')], ['(str.in_re x r)', '(= x "a")'], ['(str.in_re "a" r)']),
    'reglanvar-unknown': ([('x', 'String'), ('r', 'RegLan')], ['(str.in_re x r)', '(= x "a")'], ['(str.in_re "b" r)']),
    # a raw character outside ASCII is malformed SMT-LIB 2.6
    'raw-syntax': ([], [], ['(= (str.len "\u00e9") 1)']),
}
# a RegLan constant from the declarations
DECLARED = {
    # a datatype with a String field: the guard must find it in the declaration
    'datatype-safe': (['(declare-datatype Box ((mk (Box..s String))))', '(declare-const b Box)'], [], [], [],
                      ['(=> (= b (mk "a")) (= (str.len (Box..s b)) 1))']),
    'datatype-unsafe': (['(declare-datatype Box ((mk (Box..s String))))', '(declare-const b Box)'], [], [], [],
                        ['(= (str.len (Box..s b)) 1)']),
    'reglanconst-safe': (['(declare-const digit RegLan)'], ['(= digit (re.range "0" "9"))'], [], [],
                         ['(str.in_re "7" digit)']),
    'reglanconst-unsafe': (['(declare-const digit RegLan)'], ['(= digit (re.range "0" "9"))'], [], [],
                           ['(str.in_re "a" digit)']),
}


def graph(name, variables, axioms, steps, properties):
    locations = [{'id': 'start'}]
    edges = []
    previous = 'start'
    for k, step in enumerate(steps):
        locations.append({'id': f'l{k}'})
        edges.append({'from': previous, 'to': f'l{k}', 'assume': step})
        previous = f'l{k}'
    for k, prop in enumerate(properties):
        locations.append({'id': f'error#{k}', 'error': {'label': f'p{k}', 'kind': 'assert'}})
        edges.append({'from': previous, 'to': f'error#{k}', 'assume': f'(not {prop})'})
    return {'name': name, 'variables': [{'name': n, 'sort': s} for n, s in variables], 'axioms': axioms,
            'initial': 'start', 'locations': locations, 'edges': edges}


def write(directory, name, declarations, g):
    with open(os.path.join(directory, f'{name}.cfg.json'), 'w', encoding='utf-8') as f:
        json.dump({'format': 'cfg-smt', 'version': 1, 'source': f'{name} (hand-written, plan step 9)',
                   'declarations': declarations, 'graphs': [g]}, f, indent=1, ensure_ascii=False)


def free_text():
    """No strings: only the label and an abstraction reason mention RegLan and re.loop; the ICFG keeps z3."""
    g = graph('main', [('n', 'Int')], [], ['(= n 1)'], ['(> n 0)'])
    g['locations'][-1]['error']['label'] = 'RegLan'
    g['edges'][0]['abstraction'] = 'no SMT encoding: Natural numbers expected as indices for re.loop.'
    return g


def main():
    directory = sys.argv[1]
    os.makedirs(directory, exist_ok=True)
    write(directory, 'freetext-safe', [], free_text())
    for name, (variables, steps, properties) in CASES.items():
        write(directory, name, [], graph('main', variables, [], steps, properties))
    for name, (declarations, axioms, variables, steps, properties) in DECLARED.items():
        write(directory, name, declarations, graph('main', variables, axioms, steps, properties))


if __name__ == '__main__':
    main()
