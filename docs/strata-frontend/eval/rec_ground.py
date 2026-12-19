#!/usr/bin/env python3
"""Run Automizer and `strata verify` on every program with `rec function` that the current exporter exports (step 8:
uninterpreted `rec` functions with the values of their ground applications as axioms), in both sets. run.sh runs
the tools only on the full set; this covers the coverage-set programs that step 8 newly exports.

Usage: rec_ground.py --automizer <UAutomizer-linux> --strata <strata CLI> --exporter <strataToBoogie>
                     --regdir <regression/strata> --work <work dir of run.sh, with rec.csv>
Writes <work>/rec_ground/{automizer,strata}.csv and <work>/rec_ground.csv, with the same settings and timeouts as
run.sh.
"""
import argparse, csv, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run

def main():
    ap = argparse.ArgumentParser()
    for o in ('--automizer', '--strata', '--exporter', '--regdir', '--work'): ap.add_argument(o, required=True)
    ap.add_argument('--timeout', type=int, default=60)
    a = ap.parse_args()
    work = os.path.abspath(a.work); sub = os.path.join(work, 'rec_ground'); os.makedirs(sub, exist_ok=True)
    corpus = {r['id']: r for r in csv.DictReader(open(os.path.join(work, 'corpus.csv')))}
    exp = {r['id']: r for r in csv.DictReader(open(os.path.join(work, 'exporter.csv')))}
    rec = list(csv.DictReader(open(os.path.join(work, 'rec.csv'))))
    todo = [corpus[r['id']] for r in rec if exp[r['id']]['exp_class'] == 'exported']
    ns = argparse.Namespace(exporter=a.exporter, automizer=a.automizer, strata=a.strata, regdir=a.regdir,
                            timeout=a.timeout, jobs_automizer=4, jobs_strata=4, reparse=False)
    ult = run.automizer(ns, sub, todo) if todo else {}
    sv = run.strata_verify(ns, sub, todo) if todo else {}
    rows = []
    for r in rec:
        if exp[r['id']]['exp_class'] != 'exported': continue
        r = dict(r); r.update(ult.get(r['id'], {})); r.update(sv.get(r['id'], {}))
        rows.append(r)
    fields = list(rec[0].keys()) + ['ult', 'ult_detail', 'ult_time', 'sv', 'sv_counts', 'sv_detail', 'sv_flags',
                                    'sv_time']
    run.write_csv(os.path.join(work, 'rec_ground.csv'), rows, fields)
    print(f'{len(rec)} programs with rec, {len(todo)} exported', file=sys.stderr)

if __name__ == '__main__':
    main()
