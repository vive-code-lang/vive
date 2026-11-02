"""Run the archived four-arm permutation or six-arm Williams schedule on both full films."""
import argparse
from itertools import permutations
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
from reservation_products.images.registered_avi.schedule import paths


def orders(arms,cohort,rng):
    if cohort=='scalar':
        result = list(permutations(arms))
        rng.shuffle(result)
        return result
    result = []
    for _ in range(4):
        rows = [[arms[(v+k)%6] for v in (0,1,5,2,4,3)] for k in range(6)]
        rng.shuffle(rows)
        result.extend(rows)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cohort',choices=('scalar','packed'))
    p.add_argument('--cache',type=Path,required=True)
    p.add_argument('--sources',type=Path,required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--input',action='append',default=[])
    p.add_argument('--arm',action='append',default=[])
    p.add_argument('--cpu',type=int)
    args = p.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    sibling = sibling_ticks.sibling_of(args.cpu) if args.cpu is not None else None
    study = studies()['cyuv-row-packing']
    work = args.artifacts.resolve()
    work.mkdir(parents=True,exist_ok=True)
    products = Products(args.cache.resolve(),paths(args.arm),paths(args.input),args.sources.resolve())
    jobs = {job.name:job for job in study.driver().jobs(study,products,work)}
    arms = [a for a in study.manifest['arms'] if args.cohort=='packed' or not a.endswith('-packed')]
    rng = random.Random(study.manifest[args.cohort+'_schedule']['seed'])
    rows,summary = [],{}
    for codec in ('cyuv','aura'):
        for mode in ('resident','file','pipe'):
            job = jobs[codec+'-'+mode]
            batch = []
            for sequence in orders(arms,args.cohort,rng):
                group = {'case':job.name,'order':sequence,'arms':{}}
                before = sibling_ticks.sample(sibling)
                for arm in sequence:
                    event = arguments([str(x) for x in job.commands[arm][2:]])
                    if args.cohort=='packed':
                        event.children = 4
                    group['arms'][arm] = measure(event,retain_output=False)
                group.update(sibling_ticks.delta(sibling,before,sibling_ticks.sample(sibling)))
                batch.append(group)
            rows.extend(batch)
            summary[job.name] = {arm+'/'+ref:median(row['arms'][arm]['operation_ns']/row['arms'][ref]['operation_ns'] for row in batch)
                for arm in arms for ref in arms if arm.split('-')[0]==ref.split('-')[0] and arm!=ref and (ref.endswith('stock') or (arm.endswith('packed') and ref.endswith('scalar')))}
    receipt = dict(cohort=args.cohort,groups=len(rows),native_children=sum(r['children'] for g in rows for r in g['arms'].values()),summary=summary,rows=rows)
    (work/'schedule.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
