"""Run the original interleaved six-cell schedule for the five separately linked AVCodec programs."""
import argparse
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from run import Products
from reservation_products import studies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,required=True)
    parser.add_argument('--sources',type=Path,required=True)
    parser.add_argument('--counts',type=Path,default=HERE/'original-counts.json')
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--arm',action='append',default=[],metavar='NAME=PATH')
    parser.add_argument('--cpu',type=int)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    work = args.artifacts.resolve()
    work.mkdir(parents=True)
    overrides = {a:Path(p).resolve() for a,p in (item.split('=',1) for item in args.arm)}
    products = Products(args.cache.resolve(),overrides,{'counts':args.counts.resolve()},args.sources.resolve())
    study = studies()['cyuv-stride-allocator']
    jobs = {j.name:j for j in study.driver().jobs(study,products,work)}
    # The retained operator enumerates the packet generator first, then ratios in ascending order.
    cells = sorted((j for j in jobs.values() if j.name.startswith('direct-')),
                   key=lambda j:(0 if '-raw-' in j.name else 1,int(j.name.split('x')[1].split('-')[0]),int(j.name.rsplit('-',1)[1])))
    roles = ['stock','parent','ship','cpp','native-c']
    blocks = json.loads(args.counts.read_text())['direct_blocks']
    rng = random.Random(912731)
    rows = []
    for block in range(blocks):
        rng.shuffle(cells)
        for cell in cells:
            order = roles.copy()
            rng.shuffle(order)
            for role in order:
                output = json.loads(subprocess.check_output(list(map(str,cell.commands[role]))))
                rows.append(dict(block=block,case=cell.name,arm=role,**output))
    summary = {}
    for cell in cells:
        by_role = {a:{r['block']:r['operation_ns']/r['registered_frames'] for r in rows if r['case']==cell.name and r['arm']==a} for a in roles}
        ratios = {}
        for arm in ('parent','stock','cpp'):
            vals = [ns/by_role[arm][i] for i,ns in by_role['ship'].items()]
            boot = sorted(median(rng.choices(vals,k=len(vals))) for _ in range(2000))
            ratios['ship/'+arm] = [median(vals),boot[50],boot[-51]]
        summary[cell.name] = dict(ns_per_frame={a:median(v.values()) for a,v in by_role.items()},ratios=ratios)
    (work/'direct-schedule.json').write_text(json.dumps(dict(blocks=blocks,roles=roles,rows=rows,summary=summary),indent=2)+'\n')


if __name__=='__main__':
    main()
