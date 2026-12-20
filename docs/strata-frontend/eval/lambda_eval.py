#!/usr/bin/env python3
"""Step 15: run Automizer and `strata verify` on every corpus program that the plugin accepts since step 15
(function-typed values and lambdas, docs/strata-frontend/LAMBDAS.md) and rejected in step 14, and tabulate how the
two tools agree.

Usage: lambda_eval.py --automizer <UAutomizer-linux> --strata <strata CLI> --exporter <strataToBoogie>
                      --regdir <regression/strata> --work <work dir of run.sh, with corpus.csv>
                      --before <plugin_census.csv of step 14> --after <plugin_census.csv of step 15>
       lambda_eval.py --analyze <work>/lambda_eval.csv
The step-14 census is in the history: git show ea42c8c418:docs/strata-frontend/eval/plugin_census.csv; the step-15
one is eval/plugin_census.csv. The result of step 15 is eval/lambda_eval.csv.
Writes <work>/lambda_eval/{automizer,strata}.csv and <work>/lambda_eval.csv, with the settings and timeouts of
run.sh (AutomizerBpl.xml and --settings of the regression folder, 60 s).
"""
import argparse, collections, csv, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run


def read(path):
    return {r['id']: r for r in csv.DictReader(open(path))}


def analyze(rows):
    """Prints Automizer's verdicts against Strata's, and the programs where they disagree."""
    table = collections.Counter((r['ult'], r['sv']) for r in rows)
    ult = sorted({k[0] for k in table}); sv = sorted({k[1] for k in table})
    print(f'{len(rows)} newly accepted programs\n')
    print('| Automizer \\ Strata | ' + ' | '.join(sv) + ' |')
    print('|---|' + '---|' * len(sv))
    for u in ult:
        print(f'| {u} | ' + ' | '.join(str(table.get((u, s), 0)) for s in sv) + ' |')
    opposite = [r for r in rows if (r['ult'] == 'SAFE' and r['sv'] == 'some fail')
                or (r['ult'] == 'UNSAFE' and r['sv'] == 'all pass')]
    print(f'\nopposite verdicts: {len(opposite)}')
    for r in opposite:
        print(f"  {r['id']} {r.get('source', '')}: Automizer {r['ult']}, Strata {r['sv']}")
    times = sorted(float(r['ult_time']) for r in rows if r.get('ult_time'))
    if times:
        print(f'Automizer time: median {times[len(times) // 2]:.1f} s, max {times[-1]:.1f} s')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--analyze')
    for o in ('--automizer', '--strata', '--exporter', '--regdir', '--work', '--before', '--after'):
        ap.add_argument(o)
    ap.add_argument('--timeout', type=int, default=60)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--settings', default='AutomizerBpl.epf', help='Automizer settings file in the regression folder')
    a = ap.parse_args()
    if a.analyze:
        analyze(list(csv.DictReader(open(a.analyze))))
        return
    for o in ('automizer', 'strata', 'exporter', 'regdir', 'work', 'before', 'after'):
        if getattr(a, o) is None:
            ap.error(f'--{o} is required')
    work = os.path.abspath(a.work); sub = os.path.join(work, 'lambda_eval'); os.makedirs(sub, exist_ok=True)
    corpus = read(os.path.join(work, 'corpus.csv'))
    before, after = read(a.before), read(a.after)
    todo = [corpus[i] for i, r in after.items()
            if r['status'] == 'accepted' and before.get(i, {}).get('status') == 'rejected']
    ns = argparse.Namespace(exporter=a.exporter, automizer=a.automizer, strata=a.strata, regdir=a.regdir,
                            timeout=a.timeout, settings=a.settings, jobs_automizer=a.jobs, jobs_strata=a.jobs,
                            reparse=False)
    ult = run.automizer(ns, sub, todo) if todo else {}
    sv = run.strata_verify(ns, sub, todo) if todo else {}
    rows = []
    for p in todo:
        r = {'id': p['id'], 'set': p['set'], 'source': p['source'],
             'features_before': before[p['id']]['features']}
        r.update(ult.get(p['id'], {})); r.update(sv.get(p['id'], {}))
        rows.append(r)
    fields = ['id', 'set', 'source', 'features_before', 'ult', 'ult_detail', 'ult_time', 'sv', 'sv_counts',
              'sv_detail', 'sv_flags', 'sv_time']
    out = os.path.join(work, 'lambda_eval.csv')
    run.write_csv(out, rows, fields)
    print(f'{len(todo)} programs newly accepted; written to {out}', file=sys.stderr)
    analyze(rows)


if __name__ == '__main__':
    main()
