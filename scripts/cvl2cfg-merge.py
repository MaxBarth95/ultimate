"""Joins the files that cvl2cfg.sh wrote for the rules into one, with one graph per file: cvl2cfg-merge.py <outdir> <file>

The checks of the rules (rule_not_vacuous and so on) are left out, as an error location that is reached is good there.
"""
import collections, json, sys

out, target = sys.argv[1:]
rules = json.load(open(f'{out}/settings.json'))['rules']
files = [json.load(open(f'{out}/{f}')) for r in rules for f in r['files']]
if not files:
    sys.exit('cvl2cfg: no rule to check')


def ranged(graph):
    """All objects of the graph that may have a source position."""
    for x in graph['locations']:
        yield from (x[k] for k in ('error', 'cover') if k in x)
    yield from graph['edges']


# A file names one source for all its positions. Rules from another spec, an imported one, lose theirs.
source = collections.Counter(f['source'] for f in files if any('range' in x for g in f['graphs'] for x in ranged(g)))
source = source.most_common(1)[0][0] if source else files[0]['source']
declarations, names = {}, set()
for f in files:
    for d in f['declarations']:
        name = d.split()[1]
        if declarations.setdefault(name, d) != d:
            sys.exit(f'cvl2cfg: the rules declare {name} differently')
    for g in f['graphs']:
        if g['name'] in names:
            sys.exit(f"cvl2cfg: two graphs are named {g['name']}")
        names.add(g['name'])
        if f['source'] != source:
            for x in ranged(g):
                x.pop('range', None)
with open(target, 'w') as t:
    json.dump({'format': 'cfg-smt', 'version': max(f['version'] for f in files), 'source': source,
               'declarations': list(declarations.values()), 'graphs': [g for f in files for g in f['graphs']]}, t, indent=1)
