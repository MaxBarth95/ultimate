#!/usr/bin/env python3
"""All violations: Automizer with AutomizerBpl.epf (stops at the first violation) against AutomizerBpl-Strata.epf
("Stop after first violation was found" off), and each failing check against `strata verify`'s obligations.

Usage: all_violations.py <work default> <work strata-epf> <out.csv>
Both work directories come from run.py with the same --only ids; the second one with --settings
AutomizerBpl-Strata.epf. Reads their automizer.csv and logs/<id>.{ultimate,strata}.log.

Matching a check with an obligation: by label, and by line when a label occurs more than once. Two renamings are
undone: Strata's call elimination names a precondition `$__callElimAssert_<label>_<n>`, and Strata reports both
checks of a loop's `decreases` (Automizer: `measure_lb`, `measure_decrease`) as one obligation
`insertLoopInvAssert_measure_loop_<n>`.
"""
import csv, os, re, sys
from collections import Counter

RES = re.compile(r'^\s+- (\w+)(?: \[Line: (\d+)\])?: (.*)$', re.M)
SV = re.compile(r'(?:\((\d+), \d+\)|\(\((\d+), \d+\)-\(\d+, \d+\)\)) \[([^\]]*)\]: (✅|❌|❓|🚨|🔶|➕|✖️|➖|✔️)')

def norm_strata(label):
    m = re.match(r'\$__callElimAssert_(.*)_\d+$', label)
    if m: return m.group(1)
    if re.match(r'insertLoopInvAssert_measure_loop_\d+$', label): return 'measure'
    return label

def norm_ult(msg):
    m = re.match(r'(?:assertion|postcondition|lemma|check)\s+(\S+)', msg) or re.match(r'precondition (\S+) of', msg)
    if not m: return None  # e.g. "loop invariant": unnamed
    return 'measure' if m.group(1) in ('measure_lb', 'measure_decrease') else m.group(1)

def automizer(work, i):
    log = open(os.path.join(work, 'logs', i + '.ultimate.log'), errors='replace').read()
    m = re.search(r'^RESULT: (.*)$', log, re.M)
    r = m.group(1) if m else ''
    v = 'UNSAFE' if 'incorrect' in r else 'SAFE' if 'correct' in r else 'TIMEOUT' if 'imeout' in r else 'other'
    return v, [(k, int(ln) if ln else None, msg) for k, ln, msg in RES.findall(log)]

def strata(work, i):
    txt = open(os.path.join(work, 'logs', i + '.strata.log'), errors='replace').read()
    st = {'❌': 'fail', '✅': 'pass'}
    return [(int(a or b), norm_strata(lab), st.get(e, 'unknown')) for a, b, lab, e in SV.findall(txt)]

def lookup(obs, line, label):
    cand = [o for o in obs if o[1] == label]
    if len(cand) > 1: cand = [o for o in cand if o[0] == line] or cand
    return cand[0] if cand else None

def main():
    wd, ws, out = sys.argv[1:4]
    times = {w: {r['id']: float(r['ult_time']) for r in csv.DictReader(open(os.path.join(w, 'automizer.csv')))}
             for w in (wd, ws)}
    total, rows = Counter(), []
    for i in times[ws]:
        vd, rd = automizer(wd, i); vs, rs = automizer(ws, i); obs = strata(ws, i)
        kd = Counter(k for k, _, _ in rd); ks = Counter(k for k, _, _ in rs)
        cex = [(ln, norm_ult(msg)) for k, ln, msg in rs if k == 'CounterExampleResult']
        held = {(ln, norm_ult(msg)) for k, ln, msg in rs if k == 'PositiveResult'}
        c = Counter()
        matched = set()
        for ln, lab in cex:
            o = lookup(obs, ln, lab)
            c[f'cex_strata_{o[2] if o else "none"}'] += 1
            if o: matched.add(o)
        for o in obs:  # obligations Strata fails and Automizer does not report as violated
            if o[2] == 'fail' and o not in matched:
                c['strata_fail_ult_holds' if any(lab == o[1] for _, lab in held) else 'strata_fail_ult_other'] += 1
        total.update(c)
        total[f'verdict {vd} -> {vs}'] += 1
        for k in set(kd) | set(ks): total[f'default {k}'] += kd[k]; total[f'strata-epf {k}'] += ks[k]
        rows.append(dict(id=i, verdict_default=vd, verdict_strata_epf=vs,
                         cex_default=kd['CounterExampleResult'], not_analyzed_default=kd['NotAnalyzedResult'],
                         cex_strata_epf=ks['CounterExampleResult'], not_analyzed_strata_epf=ks['NotAnalyzedResult'],
                         timeout_strata_epf=ks['TimeoutResultAtElement'], unknown_strata_epf=ks['UnprovableResult'],
                         sv_fail=sum(o[2] == 'fail' for o in obs),
                         cex_sv_fail=c['cex_strata_fail'], cex_sv_unknown=c['cex_strata_unknown'],
                         cex_sv_pass=c['cex_strata_pass'], cex_sv_none=c['cex_strata_none'],
                         sv_fail_ult_holds=c['strata_fail_ult_holds'], sv_fail_ult_other=c['strata_fail_ult_other'],
                         time_default=times[wd][i], time_strata_epf=times[ws][i]))
    with open(out, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
    keys = ('verdict', 'default CounterExample', 'default NotAnalyzed', 'strata-epf CounterExample',
            'strata-epf NotAnalyzed', 'strata-epf Timeout', 'strata-epf Unprovable', 'cex_', 'strata_fail')
    for k, v in sorted(total.items()):
        if k.startswith(keys): print(f'{k}: {v}')
    same = sum(r['cex_sv_fail'] == r['cex_strata_epf'] and not r['sv_fail_ult_holds'] and not r['sv_fail_ult_other']
               for r in rows)
    print(f'programs where the violated checks are exactly the obligations Strata fails: {same} of {len(rows)}')
    print(f'run time: default {sum(times[wd].values()):.0f} s, strata-epf {sum(times[ws].values()):.0f} s')

if __name__ == '__main__':
    main()
