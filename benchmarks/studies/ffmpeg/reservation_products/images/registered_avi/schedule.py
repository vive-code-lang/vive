"""Recreate the original ordered CLJR or WNV1 source, operation, transport and child cohort."""
import argparse
import itertools
import json
import os
from pathlib import Path
import random
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from run import Products
import sibling_ticks
from reservation_products import studies
from reservation_products.images.registered_avi.events import arguments,measure


def paths(values):
    return {k:Path(v).resolve() for k,v in (s.split('=',1) for s in values)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('family',choices=('cljr-codec','wnv1-readers','wnv1-stripped'))
    p.add_argument('--cache',type=Path,required=True)
    p.add_argument('--sources',type=Path,required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--arm',action='append',default=[],metavar='NAME=PATH')
    p.add_argument('--input',action='append',default=[],metavar='NAME=PATH')
    p.add_argument('--cpu',type=int)
    args = p.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    work = args.artifacts.resolve()
    work.mkdir(parents=True)
    study = studies()[args.family]
    inputs = paths(args.input)
    if args.family=='cljr-codec':
        inputs.setdefault('counts',study.directory/'original-counts.json')
    products = Products(args.cache.resolve(),paths(args.arm),inputs,args.sources.resolve())
    jobs = {j.name:j for j in study.driver().jobs(study,products,work)}
    plan = study.manifest['schedule']
    groups = list(itertools.product(('release','git'),plan['operations'],plan['modes'],range(plan['replicates']),
                                    itertools.permutations(plan['roles'])))
    random.Random(plan['seed']).shuffle(groups)
    rows = []
    sibling = sibling_ticks.sibling_of(args.cpu) if args.cpu is not None else None
    for origin,operation,mode,repeat,order in groups:
        before = sibling_ticks.sample(sibling)
        job = jobs[operation+'-'+mode]
        row = dict(origin=origin,operation=operation,mode=mode,replicate=repeat,order=order,arms={})
        for role in order:
            argv = job.commands[origin+'-'+role]
            result = measure(arguments(list(map(str,argv[2:]))),retain_output=False)
            row['arms'][role] = dict(metric_ns_per_unit=result['operation_ns']/job.units,**result)
        row.update(sibling_ticks.delta(sibling,before,sibling_ticks.sample(sibling)))
        rows.append(row)
    summary = {}
    for origin,op,mode in itertools.product(('release','git'),plan['operations'],plan['modes']):
        subset = [r for r in rows if (r['origin'],r['operation'],r['mode'])==(origin,op,mode)]
        summary['/'.join((origin,op,mode))] = {a+'/stock':median(r['arms'][a]['metric_ns_per_unit']/r['arms']['stock']['metric_ns_per_unit'] for r in subset) for a in plan['roles'] if a!='stock'}
    (work/'schedule.json').write_text(json.dumps(dict(groups=len(rows),native_children=sum(v['children'] for r in rows for v in r['arms'].values()),
                                     original_order=plan,summary=summary,rows=rows),separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
