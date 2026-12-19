#!/usr/bin/env python3
"""Classify the results of run.sh and print the tables of evaluation.md.

Usage: analyze.py <work dir> [<out csv>]
Reads <work>/results.csv (and rec.csv, rec_axiom.csv if present). Prints markdown to stdout. With <out csv>, also
writes results.csv plus the columns `feature`, `class` and `note` (the CSV kept in docs/strata-frontend/eval/).

Classes of a full-set program:
  agree                 both decide, same verdict (for UNSAFE: Automizer's failing check is one Strata fails)
  (a)-(e)               a disagreement, see evaluation.md; assigned by hand in OVERRIDES after reading the program
  rejected: <feature>   the exporter rejects it (exit 4), so there is nothing to compare. Since step 13 the plugin
                        rejects instead (Automizer `rejected`); <feature> is then the first of the plugin's
                        rejections in <work>/plugin_census.csv (plugin_census.py), if that file is there
  heap API              needs `--heap-api on`; the exporter has no heap API and rejects it (exit 4 since step 8,
                        before: Strata's type error, exit 1)
  not standalone        Strata itself rejects it (ill-typed on purpose, missing context, failing termination check)
"""
import collections, csv, os, re, sys

FEATURES = [
    (r'`cover`', 'cover'),
    (r'recursive functions are not supported', 'rec function'),
    (r'application of `rec` function `[^`]*` to arguments that are not ground', 'rec function applied to non-ground arguments'),
    (r'at ground arguments: Strata\'s evaluator', 'rec function: value at ground arguments not computed'),
    (r'`rec` function `[^`]*` (without parameters|marked unverified|without a body)', 'rec function without parameters or unverified'),
    (r'the heap API', 'heap API'),
    (r'strings are not supported|string literal|function `CpStr|regular expressions', 'strings, regex'),
    (r'sequences are not supported|sequence operation', 'sequences'),
    (r'sets are not supported|set operation', 'sets'),
    (r'function-typed values|lambda expression|application of a non-function', 'lambdas, function-typed values'),
    (r'datatype facts cover only', 'datatype quantifier that needs a witness'),
    (r'datatype `[^`]*` with type parameters', 'datatype with type parameters'),
    (r'polymorphic procedure', 'polymorphic procedure'),
    (r'polymorphic lemma', 'polymorphic lemma'),
    (r'polymorphic `rec` function, or polymorphic function with partial', 'polymorphic function with generated lemmas'),
    (r'type with parameters', 'type with parameters'),
    (r'after the first procedure or lemma', 'axiom or distinct after the first procedure'),
    (r'top-level block command', 'top-level block command'),
    (r'map operation', 'map operation'),
    (r'conversion from', 'bitvector conversion'),
]

def feature(msg):
    for pat, name in FEATURES:
        if re.search(pat, msg): return name
    return 'other: ' + msg[:60]

# Disagreements, classified by hand after reading each program (see evaluation.md).
OVERRIDES = {
    'f_Examples_IrrelevantAxioms': ('(d)', 'quantified axioms over uninterpreted functions: z3 finds no model; timeout also with FPandBP'),
    'f_Examples_TwoLoops': ('(d)', 'timeout with the default settings; SAFE with FPandBP'),
    'e_f62e7aa2a9': ('(d)', 'axiom forall y :: f(y) > y; timeout in IcfgBuilder, also with FPandBP'),
    'e_0f56940737': ('(d)', 'nonlinear invariant (Gauss sum); SAFE with FPandBP'),
    'e_8450bc0fa7': ('(d)', 'nonlinear invariants; SAFE with FPandBP'),
    'e_1293795706': ('(d)', 'Ultimate: "support for alternating quantifiers not yet implemented" (assume forall, assume exists)'),
    'e_ed1ac9f523': ('(d)', 'Ultimate: "support for alternating quantifiers not yet implemented"'),
    'e_43504ff741': ('(e)', 'p(7) follows from the axiom at x = 6; z3 under Strata does not instantiate the trigger p(x+1)'),
    'e_c90edbd6ec': ('(e)', 'as above, with p(Validity), Validity == 7'),
    'e_4ba4bdadb7': ('(e)', 'q(5) does not follow (axiom needs x > 5); Strata cannot confirm the model'),
    'e_e23ccc7c6a': ('(e)', 'lemma f(0) > 1 is false (f = 1 satisfies the axiom f(x) > 0); Strata cannot confirm the model'),
    'e_398c755b63': ('(e)', 'f(3) == 4 is false under axiom f(x) == x; Strata cannot confirm the model'),
    'e_656ec9fe10': ('(e)', 'as above, without ascriptions'),
    'e_0dd999a51d': ('(e)', 'loop(xs) calls loop(xs): does not terminate; the lemma is false for xs = Cons(..), Strata cannot confirm the model'),
    'e_4a99c8331e': ('(e)', 'f(Nil) calls f(Nil): does not terminate; adtRank(Nil) = 0 refutes 0 < adtRank(xs); Strata cannot confirm the model'),
    'e_a0e46c62f1': ('(e)', 'f(Nil) calls g(Nil) calls f(Nil): does not terminate; Strata cannot confirm the model'),
    'e_888e4b6459': ('(e)', 'f(t, k) calls f(t, k) on a Leaf: does not terminate; Strata cannot confirm the model'),
    'e_c88faf020b': ('(a)', 'the call enters Proc: g = 16 contradicts free ensures g < 10, so the assert after the call is unreachable'),
    'e_c00fc80762': ('(a)', 'map extensionality: Ultimate\'s maps are extensional (PLAN, known difference)'),
    'e_125755790e': ('(a)', 'the loop is iterated: x == 2 in the first iteration; Strata cuts the loop (no invariant)'),
    'e_76b3c8c39f': ('(a)', '`decreases n` (marked WRONG in the source) does not decrease; Strata reports the cut loop\'s check unknown'),
    'e_6bc3c5ffff': ('(a)', 'k reaches 0 after the first iteration, so the measure i / k divides by zero; Strata havocs k at the cut'),
    'e_b1d7e6ccca': ('(a)', 'at loop exit i == n, so the invariant divides by zero; Strata reports the cut loop\'s check unknown'),
}

def ult_cell(r):
    v = r['ult']
    if v == 'UNSAFE':
        m = re.search(r'CEX@(\d+):([^;]*)', r['ult_detail'])
        return f"UNSAFE ({m.group(2).split(' (')[0].strip()}, line {m.group(1)})" if m else 'UNSAFE'
    if v == 'rejected': return 'rejected'
    if v == 'rejected (parse/type)': return 'rejected (parse/type error)'
    return v

def sv_cell(r):
    v = r['sv']
    p, f, u = (r['sv_counts'] or '0/0/0').split('/')
    flags = f" [{r['sv_flags']}]" if r['sv_flags'] else ''
    if v == 'all pass': return f'all pass ({p}){flags}'
    if v == 'some fail': return f'some fail ({f} of {int(p) + int(f) + int(u)}){flags}'
    if v == 'unknown': return f'unknown ({u} of {int(p) + int(u)}){flags}'
    return v + flags

PLUGIN = {}  # id -> features of the plugin's rejections (plugin_census.csv), since step 13


def classify(r):
    if r['set'] != 'full':
        return '', ''
    if r['id'] in OVERRIDES and not (r['exp_class'] == 'exported' and r['ult'] == 'rejected'):
        return OVERRIDES[r['id']]
    ec = r['exp_class']
    if ec == 'unsupported' and feature(r['exp_msg']) == 'heap API':
        if r['strata_tc'] == 'accepted with --heap-api on': return 'heap API', 'Strata verifies it with --heap-api on'
        return 'not standalone', 'Strata rejects it, also with --heap-api on: ' + (r['sv_detail'] or r['strata_tc_msg'])[:90]
    if ec == 'unsupported': return 'rejected: ' + feature(r['exp_msg']), ''
    if ec == 'parse/type error':
        if r['strata_tc'] == 'accepted with --heap-api on': return 'heap API', 'Strata verifies it with --heap-api on'
        return 'not standalone', 'Strata rejects it: ' + (r['sv_detail'] or r['strata_tc_msg'])[:90]
    if ec != 'exported': return '(c)', 'exporter ' + ec
    u, s = r['ult'], r['sv']
    if u == 'rejected':
        fs = PLUGIN.get(r['id'], '')
        return 'rejected: ' + (fs.split(';')[0] if fs else 'by the plugin'), 'plugin: ' + fs.replace(';', ', ')
    if u == 'SAFE' and s == 'all pass': return 'agree', ''
    if u == 'UNSAFE' and s == 'some fail':
        cex = re.findall(r'CEX@\d+:([^;]*)', r['ult_detail'])
        fails = [l for l, k in re.findall(r'([^;\s]+):(fail)', r['sv_detail'])]
        words = {w for c in cex for w in re.findall(r'[\w.$]+', c) if len(w) > 1 and w not in
                 ('precondition', 'postcondition', 'assertion', 'check', 'lemma', 'loop', 'invariant', 'the', 'of')}
        ok = any(w in f for w in words for f in fails)
        return ('agree', '') if ok else ('check', 'labels differ')
    return 'check', 'not classified'

def main():
    work = sys.argv[1]
    rows = list(csv.DictReader(open(os.path.join(work, 'results.csv'))))
    pc = os.path.join(work, 'plugin_census.csv')
    if os.path.exists(pc):
        PLUGIN.update({p['id']: p['features'] for p in csv.DictReader(open(pc))})
    for r in rows:
        r['feature'] = feature(r['exp_msg']) if r['exp_class'] == 'unsupported' else \
            PLUGIN.get(r['id'], '').split(';')[0] if r.get('ult') == 'rejected' or (
                r['set'] != 'full' and PLUGIN.get(r['id'])) else ''
        r['class'], r['note'] = classify(r)
    if len(sys.argv) > 2:
        with open(sys.argv[2], 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
    full = [r for r in rows if r['set'] == 'full']
    cov = [r for r in rows if r['set'] == 'coverage']
    P = print
    P('## counts\n')
    for name, rs in (('full', full), ('coverage', cov)):
        P(f'{name}: {len(rs)} programs;', dict(collections.Counter(r['exp_class'] for r in rs)))
        P('  strata type check:', dict(collections.Counter(r['strata_tc'] for r in rs)))
    P('full Automizer:', dict(collections.Counter(r['ult'] for r in full)))
    P('full strata:', dict(collections.Counter(r['sv'] for r in full)))
    exp = [r for r in full if r['exp_class'] == 'exported']
    P('exported pairs:', collections.Counter((r['ult'], r['sv']) for r in exp).most_common())
    P('full classes:', collections.Counter(r['class'].split(':')[0] for r in full).most_common())
    P('\n## coverage by outcome\n')
    def outcome(r):
        if r['exp_class'] == 'exported': return 'exported'
        if r['exp_class'] == 'unsupported' and feature(r['exp_msg']) == 'heap API':
            if r['strata_tc'] == 'accepted with --heap-api on': return 'heap API (exit 4)'
            return 'not standalone (Strata rejects it)'
        if r['exp_class'] == 'unsupported': return 'unsupported'
        if r['exp_class'] == 'parse/type error':
            if r['strata_tc'] == 'accepted with --heap-api on': return 'heap API (type error without --heap-api)'
            return 'not standalone (Strata rejects it)' if r['id'] not in ('e_73dbd4642a',) else 'parse/type error, Strata accepts'
        return r['exp_class']
    for name, rs in (('full', full), ('coverage', cov), ('both', full + cov)):
        P(name, collections.Counter(outcome(r) for r in rs).most_common())
    P('\n## unsupported features (first diagnostic)\n')
    P('| Feature | full | coverage | total |\n|---|---|---|---|')
    cf = collections.Counter(r['feature'] for r in full if r['feature'] and r['feature'] != 'heap API')
    cc = collections.Counter(r['feature'] for r in cov if r['feature'] and r['feature'] != 'heap API')
    for k, _ in (cf + cc).most_common():
        P(f'| {k} | {cf[k]} | {cc[k]} | {cf[k] + cc[k]} |')
    P(f"| **total** | {sum(cf.values())} | {sum(cc.values())} | {sum(cf.values()) + sum(cc.values())} |")
    P('\n## full table\n')
    P('| # | Source | Automizer | strata verify | Class | Note |\n|---|---|---|---|---|---|')
    order = {'agree': 0, '(a)': 1, '(b)': 1, '(c)': 1, '(d)': 1, '(e)': 1, 'check': 1}
    for i, r in enumerate(sorted(full, key=lambda r: (r['source'].split('#')[0], int(re.sub(r'.*#(\d+)@.*', r'\1', r['source'])) if '#' in r['source'] else 0)), 1):
        src = r['source'].replace('StrataTest/Languages/Core/Examples/', 'Core/Examples/')
        P(f"| {i} | `{src}` | {ult_cell(r)} | {sv_cell(r)} | {r['class']} | {r['note'].replace('|', '/')} |")
    for extra in ('rec.csv', 'rec_axiom.csv'):
        p = os.path.join(work, extra)
        if not os.path.exists(p): continue
        rr = list(csv.DictReader(open(p)))
        P(f'\n## {extra}\n')
        if extra == 'rec.csv':
            only = [r for r in rr if r['stub_class'] == 'exported']
            P('programs with rec:', collections.Counter(r['set'] for r in rr))
            P('rec-only:', collections.Counter(r['set'] for r in only))
            P('rec-only by measure:', collections.Counter((r['set'], r['measure']) for r in only))
            P('rec-only first diag is rec:', collections.Counter((r['set'], r['orig_rec']) for r in only))
            P('rec-only props:', collections.Counter((r['measure'], r['requires'], r['poly'], r['mutual']) for r in only))
            P('rec, not only:', collections.Counter((r['set'], r['orig_class'], r['stub_class']) for r in rr if r['stub_class'] != 'exported'))
        else:
            P('old exporter:', collections.Counter((r['set'], r['old_exit'], feature(r['old_msg']) if r['old_msg'] else '') for r in rr))
            ex = [r for r in rr if r['old_exit'] == '0']
            P('Automizer:', collections.Counter(r.get('ult') for r in ex))
            P('strata:', collections.Counter(r.get('sv') for r in ex))
            P('pairs:', collections.Counter((r.get('ult'), r.get('sv')) for r in ex).most_common())
            times = sorted(float(r['ult_time']) for r in ex if r.get('ult_time'))
            if times: P('Automizer time: median', times[len(times) // 2], 'max', times[-1])

if __name__ == '__main__':
    main()
