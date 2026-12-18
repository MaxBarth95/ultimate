#!/usr/bin/env python3
"""Measure the step-4 `rec` encoding (commit 92ce61a1e3: defining axiom guarded by the termination lemmas) on the
programs that rec_probe.py found to be rejected only because of their `rec` functions.

Usage: rec_axiom.py --old-exporter <strataToBoogie built from 92ce61a1e3> --automizer <UAutomizer-linux>
                    --strata <strata CLI> --regdir <regression/strata> --work <work dir of run.sh>
Build the old exporter outside the repository, e.g.
    git archive 92ce61a1e3 trunk/source/StrataToBoogie | tar -x -C /tmp/old
    cp -a trunk/source/StrataToBoogie/.lake/packages /tmp/old/trunk/source/StrataToBoogie/.lake/
    (cd /tmp/old/trunk/source/StrataToBoogie && lake build strataToBoogie)
Writes <work>/rec_axiom/{automizer,strata}.csv and <work>/rec_axiom.csv. Automizer runs on the old exporter's .bpl
directly (the current plugin cannot read that commit's source map), with the same settings and timeouts as run.sh.
"""
import argparse, csv, json, os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run

def main():
    ap = argparse.ArgumentParser()
    for o in ('--old-exporter', '--automizer', '--strata', '--regdir', '--work'): ap.add_argument(o, required=True)
    ap.add_argument('--timeout', type=int, default=60)
    a = ap.parse_args()
    work = os.path.abspath(a.work); sub = os.path.join(work, 'rec_axiom'); os.makedirs(sub, exist_ok=True)
    corpus = {r['id']: r for r in csv.DictReader(open(os.path.join(work, 'corpus.csv')))}
    rec = [r for r in csv.DictReader(open(os.path.join(work, 'rec.csv'))) if r['stub_class'] == 'exported']
    rows, todo = [], []
    for r in rec:
        p = corpus[r['id']]
        res = subprocess.run([a.old_exporter, p['path'], os.path.join(sub, r['id'] + '.bpl')], capture_output=True,
                             text=True, timeout=60)
        diag = next((json.loads(l) for l in res.stdout.splitlines() if l.startswith('{')), {})
        r = dict(r, old_exit=res.returncode, old_msg=diag.get('message', '')[:200])
        rows.append(r)
        if res.returncode == 0:
            todo.append(dict(p, path=os.path.join(sub, r['id'] + '.bpl'), core=p['path']))
    ns = argparse.Namespace(exporter=a.old_exporter, automizer=a.automizer, strata=a.strata, regdir=a.regdir,
                            timeout=a.timeout, jobs_automizer=4, jobs_strata=4, reparse=False)
    ult = run.automizer(ns, sub, todo) if todo else {}
    sv = run.strata_verify(ns, sub, [dict(p, path=p['core']) for p in todo]) if todo else {}
    for r in rows:
        r.update(ult.get(r['id'], {})); r.update(sv.get(r['id'], {}))
    fields = list(rows[0].keys()) + [k for k in ('ult', 'ult_detail', 'ult_time', 'sv', 'sv_counts', 'sv_detail',
                                                 'sv_flags', 'sv_time') if k not in rows[0]]
    run.write_csv(os.path.join(work, 'rec_axiom.csv'), rows, fields)
    print(f'{len(rows)} rec-only programs, {len(todo)} exported by the old exporter', file=sys.stderr)

if __name__ == '__main__':
    main()
