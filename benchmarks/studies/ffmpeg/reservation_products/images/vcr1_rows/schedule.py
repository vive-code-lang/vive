"""Replay the accepted original ATI participant orders and report paired CPU, wall and registered time."""
import argparse
import json
import os
import shutil
from pathlib import Path
from statistics import mean,median
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from run import Products
import sibling_ticks
from reservation_products import studies
from reservation_products.images.registered_avi.events import arguments,measure
from reservation_products.images.registered_avi.schedule import paths
from reservation_products.images.vcr1_rows.marked_child import observe


def clocks(record):
    samples = record['child_samples']
    values = dict(operation_ns=record['operation_ns'],wall_ns=mean(s['wall_ns'] for s in samples),
                  child_cpu_ns=mean(s['user_ns']+s['system_ns'] for s in samples))
    if 'registered_cpu_ns' in record:
        values['registered_cpu_ns'] = record['registered_cpu_ns']
    return values


def four_arm_commands(job,work,overrides):
    commands = {}
    for origin in ('release','git'):
        for role,product in (('parent','1ad-parent'),('new','1ad-packed'),('stock','stock'),('null','1ad-packed')):
            expected,_,program,packets = job.commands[origin+'-'+product][2:]
            name = origin+'-'+role
            if name in overrides:
                program = overrides[name]
            elif role=='null':
                copy = work/(origin+'-four-arm-null')
                shutil.copy2(program,copy)
                program = copy
            commands[name] = (expected,program,packets)
    return commands


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('family',choices=('vcr1-compiler-carry','vcr1-r38-row-controls'))
    p.add_argument('--cache',type=Path,required=True)
    p.add_argument('--sources',type=Path,required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--input',action='append',default=[])
    p.add_argument('--arm',action='append',default=[])
    p.add_argument('--four-arm',action='store_true',help='replay the earlier fixed-source R34 panel')
    p.add_argument('--early-program',action='append',default=[],help='original R34 origin-role=resident for the four-arm replay')
    p.add_argument('--cpu',type=int)
    args = p.parse_args()
    if args.four_arm and args.family!='vcr1-compiler-carry':
        p.error('--four-arm selects the earlier R34 source and compiler experiment')
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    sibling = sibling_ticks.sibling_of(args.cpu) if args.cpu is not None else None
    study = studies()[args.family]
    work = args.artifacts.resolve()
    work.mkdir(parents=True,exist_ok=True)
    products = Products(args.cache.resolve(),paths(args.arm),paths(args.input),args.sources.resolve())
    jobs = {job.name:job for job in study.driver().jobs(study,products,work)}
    rows,summary = [],{}
    order_file = study.directory/('four-arm-orders.json' if args.four_arm else 'orders.json')
    early = four_arm_commands(jobs['film-five-pass-resident'],work,paths(args.early_program)) if args.four_arm else {}
    for planned in json.loads(order_file.read_text()):
        name = 'film-'+planned['mode'] if 'mode' in planned else 'film-five-pass-resident'
        job = jobs[name]
        row = dict(planned,case=name,arms={})
        before = sibling_ticks.sample(sibling)
        for role in planned['order']:
            arm = planned['origin']+'-'+role
            if args.four_arm:
                row['arms'][role] = observe(*early[arm])
            elif args.family=='vcr1-compiler-carry':
                expected,_,program,wire = job.commands[arm][2:]
                row['arms'][role] = observe(expected,program,wire)
            else:
                event = arguments(list(map(str,job.commands[arm][2:])))
                row['arms'][role] = measure(event,retain_output=False)
        row.update(sibling_ticks.delta(sibling,before,sibling_ticks.sample(sibling)))
        rows.append(row)
    if args.four_arm:
        pairs = [('new','parent'),('null','new'),('parent','stock'),('new','stock')]
    elif args.family=='vcr1-compiler-carry':
        pairs = [('1ad-parent','stock'),('1ad-packed','1ad-parent'),('40c-parent','1ad-parent'),('40c-packed','40c-parent'),
                 ('40c-packed','1ad-parent'),('40c-packed','stock'),('null','40c-packed')]
    else:
        pairs = [('release-issued','native'),('release-short','native'),('release-short','release-issued')]
    for origin,name in dict.fromkeys((r['origin'],r['case']) for r in rows):
        group = [r for r in rows if (r['origin'],r['case'])==(origin,name)]
        summary[origin+'/'+name] = {a+'/'+b:{k:median(clocks(r['arms'][a])[k]/clocks(r['arms'][b])[k] for r in group)
                              for k in clocks(group[0]['arms'][a])} for a,b in pairs}
    result = dict(groups=len(rows),native_children=sum(v['children'] for r in rows for v in r['arms'].values()),summary=summary,rows=rows)
    (work/'schedule.json').write_text(json.dumps(result,separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
