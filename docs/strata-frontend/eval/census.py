#!/usr/bin/env python3
"""Step 9: every unsupported construct of every rejected program (`strataToBoogie --all-unsupported`).

Usage: census.py <strataToBoogie> <step-8 work dir> <out dir>

Reads corpus.csv, exporter.csv and standalone.csv of the step-8 evaluation (run.py) and runs the census on every
standalone program that the exporter rejected as unsupported (exit 4) and on every exported one (exit 0), the latter
as a check: the census must find nothing there.

Writes <out dir>/census.csv, one row per program: id, set, exp_exit (the step-8 exporter), census_exit, features
(the classified features, `;`-separated, in order of first occurrence), first_ok (whether the census's first entry is
the exporter's first diagnostic), skipped (declarations the census had to skip), messages (all entries, `|`-separated).
Then prints the tables of census.md: see analyze_census().
"""
import csv, concurrent.futures as cf, itertools, json, os, re, subprocess, sys
from collections import Counter

# Ordered: the first pattern that matches names the feature.
FEATURES = [
    (r'^`cover`', 'cover'),
    (r'application of `rec` function `[^`]*` to arguments that are not ground', 'rec function applied to non-ground arguments'),
    (r'polymorphic recursion|Polymorphic recursive', 'polymorphic recursion'),
    (r"Strata's evaluator", 'rec function: value at ground arguments not computed'),
    (r'`rec` function `[^`]*` (without parameters|marked unverified|without a body)', 'rec function without parameters, body or verification'),
    (r'the heap API', 'heap API'),
    (r'strings are not supported|string literal|string operation|regular expressions|`(cp)?[sS]tring`|`regex`'
     r'|function `(Cp|U8|U16|U32)?Str\.', 'strings, regex'),
    (r'sequences are not supported|sequence operation|sequence literal|`Sequence', 'sequences'),
    (r'sets are not supported|set operation|`Set ', 'sets'),
    (r'function-typed values|lambda expression|application of a non-function|partial application|type `.*->', 'lambdas, function-typed values'),
    (r'datatype facts cover only|^`(forall|exists)` over', 'datatype quantifier that needs a witness'),
    (r'datatype `[^`]*` with type parameters|types with parameters are not supported|^type with parameters', 'parametric types and datatypes'),
    (r'polymorphic `rec` function, or polymorphic function with partial', 'polymorphic function with generated lemmas'),
    (r'polymorphic procedure|call of unknown procedure|local variable of a polymorphic type', 'polymorphic procedure'),
    (r'polymorphic lemma', 'polymorphic lemma'),
    (r'^polymorphic function$|monomorphi', 'polymorphic function (other)'),
    (r'^type variable', 'type variable'),
    (r'^unknown variable', 'unknown variable'),
    (r'after the first procedure or lemma', 'axiom or distinct after the first procedure'),
    (r'top-level block command', 'top-level block command'),
    (r'map operation|map literal', 'map operation'),
    (r'conversion from|signed conversion|bit-vector operator', 'bitvector conversion'),
]

# Follow-up entries (see censusProgram): after a recorded construct the census goes on with a default value, which
# can cause entries that are only a consequence. A type variable occurs for parametric datatypes and polymorphic
# declarations, an unknown variable for the bound variable of a lambda. They count only when no such cause is there.
POLY = {'parametric types and datatypes', 'polymorphic procedure', 'polymorphic lemma',
        'polymorphic function with generated lemmas', 'polymorphic function (other)', 'polymorphic recursion'}
FOLLOW_UPS = {'type variable': POLY, 'unknown variable': {'lambdas, function-typed values'}}

def features_of(msgs):
    fs = list(dict.fromkeys(feature(m) for m in msgs))
    return [f for f in fs if not (f in FOLLOW_UPS and FOLLOW_UPS[f] & set(fs))]

def feature(msg):
    msg = re.sub(r'^unsupported: ', '', msg)
    for pat, name in FEATURES:
        if re.search(pat, msg): return name
    return 'other: ' + msg[:70]

def read_csv(path):
    with open(path, newline='') as f: return list(csv.DictReader(f))

def census_one(exporter, row):
    p = subprocess.run([exporter, '--all-unsupported', row['path']], capture_output=True, timeout=300)
    diags = [json.loads(l) for l in p.stdout.decode('utf-8', 'replace').splitlines() if l.startswith('{')]
    msgs = [d['message'] for d in diags if d['kind'] == 'unsupported']
    skipped = [d['message'] for d in diags if d['kind'] == 'census-skipped']
    feats = features_of(msgs)
    return dict(id=row['id'], set=row['set'], exp_exit=row['exp_exit'], census_exit=p.returncode,
                features=';'.join(feats), first_ok=(not msgs) or msgs[0] == row['exp_msg'],
                skipped=len(skipped), messages='|'.join(msgs + skipped))

def analyze_census(rows):
    P = print
    for r in rows:  # classify again, so that a changed classifier needs no new run
        msgs = [m for m in r['messages'].split('|') if m.startswith('unsupported: ')]
        r['features'] = ';'.join(features_of(msgs))
    rej = [r for r in rows if r['exp_exit'] == '4' and r['features']]
    exp = [r for r in rows if r['exp_exit'] == '0']
    P(f"programs: {len(rows)}; rejected (exit 4): {len(rej)}; exported (exit 0): {len(exp)}")
    P(f"exported programs with a census entry (must be 0): {sum(1 for r in exp if r['features'])}")
    P(f"rejected programs whose first census entry is not the exporter's diagnostic: "
      f"{sum(1 for r in rej if r['first_ok'] in (False, 'False'))}")
    P(f"programs with a skipped declaration: {sum(1 for r in rows if int(r['skipped']))}")
    sets = {r['id']: set(r['features'].split(';')) for r in rej}
    full = {r['id'] for r in rej if r['set'] == 'full'}
    feats = Counter(f for s in sets.values() for f in s)
    only = Counter(next(iter(s)) for s in sets.values() if len(s) == 1)
    P('\n| Feature | Programs that use it | Blocked only by it | of them in the full set |')
    P('|---|---|---|---|')
    for f, n in feats.most_common():
        o = sum(1 for i, s in sets.items() if s == {f})
        of = sum(1 for i, s in sets.items() if s == {f} and i in full)
        P(f'| {f} | {n} | {o} | {of} |')
    P(f"\nfeatures per rejected program: {dict(sorted(Counter(len(s) for s in sets.values()).items()))}")
    # Greedy order: each round lifts the feature (or pair of features) that unblocks the most programs.
    P('\n| Round | Lift | Programs unblocked | Cumulative |')
    P('|---|---|---|---|')
    left, lifted, total = dict(sets), set(), 0
    for k in range(1, 13):
        cands = Counter(f for s in left.values() for f in s - lifted)
        best, gain = None, -1
        for f in cands:
            g = sum(1 for s in left.values() if s <= lifted | {f})
            if g > gain: best, gain = f, g
        if best is None: break
        lifted.add(best)
        done = [i for i, s in left.items() if s <= lifted]
        for i in done: del left[i]
        total += len(done)
        P(f'| {k} | {best} | {len(done)} | {total} |')
    pairs = Counter(tuple(sorted(s)) for s in sets.values() if len(s) == 2)
    P('\n| Exactly these two features | Programs |')
    P('|---|---|')
    for (a, b), n in pairs.most_common(12): P(f'| {a} + {b} | {n} |')

def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--analyze':
        analyze_census(read_csv(os.path.join(sys.argv[2], 'census.csv'))); return
    exporter, work, out = sys.argv[1:4]
    os.makedirs(out, exist_ok=True)
    corpus = {r['id']: r for r in read_csv(os.path.join(work, 'corpus.csv'))}
    stand = {r['id']: r for r in read_csv(os.path.join(work, 'standalone.csv'))}
    rows = []
    for e in read_csv(os.path.join(work, 'exporter.csv')):
        if e['exp_exit'] not in ('0', '4'): continue
        if e['exp_exit'] == '4' and not stand[e['id']]['strata_tc'].startswith('accepted'): continue
        rows.append(dict(corpus[e['id']], exp_exit=e['exp_exit'], exp_msg=e['exp_msg']))
    with cf.ThreadPoolExecutor(8) as ex:
        res = list(ex.map(lambda r: census_one(exporter, r), rows))
    fields = ['id', 'set', 'exp_exit', 'census_exit', 'features', 'first_ok', 'skipped', 'messages']
    with open(os.path.join(out, 'census.csv'), 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=fields); w.writeheader(); w.writerows(res)
    analyze_census(res)

if __name__ == '__main__':
    main()
