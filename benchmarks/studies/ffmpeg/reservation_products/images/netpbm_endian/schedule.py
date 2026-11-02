"""Replay the original participant orders, work and native clocks of a registered Netpbm study."""
import argparse
from collections import defaultdict
import gzip
import json
import os
from pathlib import Path
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from run import Products
import sibling_ticks
from reservation_products import studies
from reservation_products.prepare import named_paths
from .measurement import original_driver,prepare
from .observe import observe


def main(study_id):
    study = studies()[study_id]
    parser = argparse.ArgumentParser(description=study.manifest['title']+'. '+__doc__)
    for key in ('cache','sources','artifacts','lena'):
        parser.add_argument('--'+key,type=Path,required=True)
    parser.add_argument('--arm',action='append',default=[])
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--bounded',action='store_true',help='use 64 resident iterations and one complete file command')
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    sibling = sibling_ticks.sibling_of(args.cpu) if args.cpu is not None else None
    work = args.artifacts.resolve()
    work.mkdir(parents=True,exist_ok=True)
    products = Products(args.cache.resolve(),named_paths(args.arm),{'lena':args.lena.resolve()},args.sources.resolve())
    timing,dataset,setup,actors,cases = prepare(study,products,work)
    driver = original_driver(timing)
    with gzip.open(dataset/'groups.jsonl.gz','rt') as file:
        original = [json.loads(line) for line in file]
    calibration = []
    with gzip.open(dataset/'warm.jsonl.gz','rt') as file:
        for line in file:
            previous = json.loads(line)
            key,mode,arm = previous['case'],previous['mode'],previous['arm']
            samples = previous['observation']
            repetitions = samples['frames'] if mode=='resident' else len(samples['children'])
            calibration.append(dict(case=key,mode=mode,arm=arm,kind=previous['group'],
                                    observation=observe(driver,actors[arm],work,cases[key],mode,repetitions)))
    rows = []
    for planned in original:
        if not planned['accepted']:
            continue
        key,mode = planned['case'],planned['mode']
        repetitions = setup['repetitions'][key+'/'+mode]
        if args.bounded:
            repetitions = min(64,repetitions) if mode=='resident' else 1
        row = dict(group=planned['group'],case=key,mode=mode,order=planned['order'],repetitions=repetitions,arms={})
        before = sibling_ticks.sample(sibling)
        for arm in row['order']:
            row['arms'][arm] = observe(driver,actors[arm],work,cases[key],mode,repetitions)
        row.update(sibling_ticks.delta(sibling,before,sibling_ticks.sample(sibling)))
        rows.append(row)
    cells = defaultdict(list)
    for row in rows:
        cells[row['case']+'/'+row['mode']].append(row)
    stock,previous,selected = study.manifest['arms']
    summary = {}
    for key,group in cells.items():
        summary[key] = {a+'/'+b:{clock:median(r['arms'][a][clock]/r['arms'][b][clock] for r in group)
                                  for clock in ('operation_ns','operation_wall_ns')}
                        for a,b in ((previous,stock),(selected,stock),(selected,previous))}
    result = dict(groups=len(rows),original_attempts=len(original),arm_observations=sum(len(r['arms']) for r in rows),
                  native_children=sum(a['children'] for r in rows for a in r['arms'].values()),
                  decoded_frames=sum(a['frames'] for r in rows for a in r['arms'].values()),bounded=args.bounded,
                  summary=summary,calibration=calibration,rows=rows)
    (work/'schedule.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
