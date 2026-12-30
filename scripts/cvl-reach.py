#!/usr/bin/env python3
"""Checks with Ultimate the invariants that cvl2cfg.sh exported with CVL_REACHABLE, and gives one answer for each.

cvl-reach.py <outdir of cvl2cfg.sh> [--limit SECONDS]

correct    proved for any number of calls after the constructor
incorrect  a sequence of calls violates it
unknown    neither; it says for how many calls no violation exists, if that was proved
vacuous    the constructor can never succeed, so nothing was checked
ULTIMATE is the directory of the built Ultimate, as in cvl-eval.py. Runs the files of one invariant in parallel.
"""
import argparse, concurrent.futures as cf, importlib.util, json, os, tempfile

spec = importlib.util.spec_from_file_location('ev', os.path.dirname(os.path.realpath(__file__)) + '/cvl-eval.py')
ev = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ev)


def why(runs):
    """The reasons for an answer "unknown": Ultimate's own, or the timeouts."""
    return '; '.join(dict.fromkeys(f"{part}: {x.get('reason') or x['verdict']}" for part, x in zip(('loop', 'bounded'), runs)
                                   if x['verdict'] not in ('correct', 'incorrect')))


def answer(loop, bounded, constructor, k):
    if loop == 'correct' and bounded == 'incorrect':
        return 'CONTRADICTION'
    if constructor == 'correct':
        return 'vacuous'
    if 'incorrect' in (loop, bounded):
        return 'incorrect'
    if loop == 'correct':
        # a proof counts only if it is known that there is something to prove
        return 'correct' if constructor == 'incorrect' else 'unknown (it is open whether the constructor can succeed)'
    return 'unknown' + (f' (no violation within {k} calls)' if bounded == 'correct' and constructor == 'incorrect' else '')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('dir')
    p.add_argument('--limit', type=int, default=ev.LIMIT)
    a = p.parse_args()
    ev.LIMIT = a.limit
    d = os.path.realpath(a.dir)
    settings = json.load(open(d + '/settings.json'))
    if 'reachable' not in settings:
        raise SystemExit(f'{d} was not made with CVL_REACHABLE')
    results = {}
    with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(3) as pool:
        for r in settings['rules']:
            files = r['files'] + list(r['checks'].values())
            runs = list(pool.map(lambda f: ev.automizer(f'{d}/{f}', f'{d}/{f[:-9]}.log', tmp), files))
            v = [x['verdict'] for x in runs]
            said = answer(*v, settings['reachable'])
            if said.startswith('unknown') and why(runs):
                said += f', because {why(runs)}'
            results[r['rule'][0]] = {'answer': said, 'loop': runs[0], 'bounded': runs[1], 'constructor': runs[2]}
            print(f"{r['rule'][0]}: {results[r['rule'][0]]['answer']}  [loop {v[0]}, bounded {v[1]}, constructor {v[2]}]", flush=True)
    ev.write(d + '/reach.json', results)


if __name__ == '__main__':
    main()
