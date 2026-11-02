"""Replay the original four-arm both-end deque lifecycle clock."""
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
from types import SimpleNamespace

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.stdlib.two_buffer_deque.run import ISSUER, PERFORMANCE, prepared
from benchmarks.studies.stdlib.two_buffer_deque_clock import producer
from benchmarks.studies.stdlib.child_clock import busy
from oracle import MASK,expected

ID='stdlib-two-buffer-deque-clock'
QUICK={('words',4096,4),('owners',4096,5)}
ARMS=producer.ARMS


def case(row):
    return row['kind'],row['n'],row['mode']


def read_table(path):
    with path.open() as stream:
        return [{k:v if k in ('kind','arm') else int(v) for k,v in row.items()}
                for row in csv.DictReader(stream,delimiter='\t')]


def summarize(rows):
    cells=[]
    for kind,n,mode in sorted({case(row) for row in rows}):
        group=[row for row in rows if case(row)==(kind,n,mode)]
        blocks={}
        for row in group:
            blocks.setdefault(row['block'],{})[row['arm']]=row['elapsed_ns']
        repeats=group[0]['repeats']
        medians={arm:statistics.median(b[arm]/repeats for b in blocks.values()) for arm in ARMS}
        paired={}
        for arm in ('ring','rust','cpp'):
            ratios=[b['two']/b[arm] for b in blocks.values()]
            quartiles=statistics.quantiles(ratios,n=4,method='inclusive') if len(ratios)>1 else ratios*3
            paired[arm]={'median':statistics.median(ratios),'q1':quartiles[0],'q3':quartiles[2],
                         'pairs_above_one':sum(r>1 for r in ratios)}
        cells.append(dict(kind=kind,n=n,mode=mode,repeats=repeats,median_ns_per_lifecycle=medians,paired_two_over=paired))
    return cells


def regrade(tape):
    for recorded,row in zip(tape['plan']['rows'],tape['timings'],strict=True):
        if any(row[key]!=value for key,value in recorded.items()):
            raise ValueError('recorded timing differs from its frozen schedule')
    all_rows=tape['calibration']+tape['timings']
    for child,row in zip(tape['children'],all_rows,strict=True):
        if any(child[key]!=row[key] for key in ('kind','n','mode','arm','repeats','digest','elapsed_ns')):
            raise ValueError(f"captured child {child['pid']} disagrees with its timing row")
        if row['digest']!=(expected(*case(row))['digest']*row['repeats']&MASK) or row['elapsed_ns']<=0:
            raise ValueError(f"captured child {child['pid']} changed the complete lifecycle output")
    cells=summarize(tape['timings'])
    if cells!=tape['cells']:
        raise ValueError('the archived absolute or paired summaries differ')
    return {'profile':'original-regrade','calibration':tape['calibration'],'timings':tape['timings'],'cells':cells,
            'original_processes':len({child['pid'] for child in tape['children']})}


def short_run(products,tape,journal):
    for cell in QUICK:
        model=expected(*cell)
        for arm in ARMS:
            observed=json.loads(subprocess.check_output([products/f'{cell[0]}-{arm}-audit',str(cell[1]),str(cell[2])]))
            if any(observed[k]!=model[k] for k in ('digest','drops','live_at_close')):
                raise ValueError(f'{cell} {arm} changed the prepared lifecycle output')
    def block(rows):
        measured=[]
        for row in rows:
            ns,digest=producer.invoke(products,journal,case(row),row['arm'],producer.CALIBRATION_REPEATS)
            measured.append(row|{'repeats':producer.CALIBRATION_REPEATS,'elapsed_ns':ns,'digest':digest})
        return measured
    pilots=block(r for r in tape['calibration'] if case(r) in QUICK and r['pass']==0)
    timed=block(r for r in tape['timings'] if case(r) in QUICK and r['block']==0)
    return pilots,timed,{}


def full_run(products,tape,dest,cpu):
    if not (products/'checks.json').is_file():
        subprocess.run([sys.executable,PERFORMANCE/'check.py','--out',products],check=True)
    pilot=dest/'calibration'
    args=SimpleNamespace(products=products,out=pilot,cpu=cpu,host_window=f'Linux logical CPU {cpu}')
    producer.calibrate(args)
    proposal=json.loads((pilot/'plan.json').read_text())
    historical=tape['plan']['rows']
    changed={}
    for old,new in zip(historical,proposal['rows'],strict=True):
        if any(new[k]!=v for k,v in old.items() if k!='repeats'):
            raise ValueError('the fresh calibration changed the original four-arm order')
        if new['repeats']!=old['repeats']:
            changed['/'.join(map(str,case(old)))]=[old['repeats'],new['repeats']]
    args.out=dest/'cohort'
    args.out.mkdir()
    frozen=proposal|{'status':'historical-schedule-replay','rows':historical,
                     'rule':'Replay the original recorded repeat counts and all 24 arm permutations per cell.'}
    (args.out/'plan.json').write_text(json.dumps(frozen,indent=2)+'\n')
    producer.cohort(args)
    pilots=read_table(pilot/'calibration.tsv')
    timed=read_table(args.out/'timings.tsv')
    for old,row in zip(tape['calibration']+tape['timings'],pilots+timed,strict=True):
        if any(row[k]!=v for k,v in old.items() if k!='elapsed_ns'):
            raise ValueError('the original input, role, repeat count or output changed')
    return pilots,timed,changed


def live(args,tape):
    cpu=args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{cpu})
    products,reused=prepared(args)
    if args.artifacts:
        dest=args.artifacts.resolve()
        dest.mkdir(parents=True,exist_ok=True)
    else:
        base=args.cache/'clock-runs'
        base.mkdir(parents=True,exist_ok=True)
        dest=Path(tempfile.mkdtemp(prefix='observations-',dir=base))
    ticks=[]
    original_invoke=producer.invoke
    def observed(*args_):
        begin=busy(args.sibling)
        result=original_invoke(*args_)
        ticks.append(busy(args.sibling)-begin if begin is not None else None)
        return result
    producer.invoke=observed
    try:
        pilots,timed,changes=full_run(products,tape,dest,cpu) if args.full else short_run(products,tape,dest/'commands.jsonl')
    finally:
        producer.invoke=original_invoke
    return {'profile':'full' if args.full else 'bounded','prepared_products_reused':reused,
            'cpu':cpu,'sibling':args.sibling,'sibling_busy_ticks_per_child':ticks,
            'fresh_calibration_repeat_changes':changes,'calibration':pilots,'timings':timed,'cells':summarize(timed)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--full',action='store_true',help='run 192 pilots and all 2,304 frozen timed children')
    modes.add_argument('--regrade',action='store_true',help='regrade the original 2,496 child outputs and summaries')
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--cache',type=Path,default=Path(tempfile.gettempdir())/'vive-two-buffer-deque')
    parser.add_argument('--core',type=Path)
    parser.add_argument('--products',type=Path)
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--sibling',type=int,help='record busy ticks on the reserved SMT sibling for every child')
    parser.add_argument('--artifacts',type=Path,help='fresh directory for original child journals and streams')
    parser.add_argument('--out',type=Path)
    parser.add_argument('--cc',default='clang-18')
    parser.add_argument('--cxx',default='clang++-18')
    parser.add_argument('--rustc',default='rustc')
    parser.add_argument('--lake',default='lake')
    args=parser.parse_args();args.cache=args.cache.resolve()
    with gzip.open(HERE/'history/cohort.json.gz','rt') as stream:
        tape=json.load(stream)
    result=regrade(tape) if args.regrade else live(args,tape)
    result.update(study=ID,issuer=ISSUER,pilot_children=len(result['calibration']),
                  timed_children=len(result['timings']),complete_cells=len(result['cells']))
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        opener=gzip.open if args.out.suffix=='.gz' else open
        with opener(args.out,'wt') as stream:json.dump(result,stream,separators=(',',':'))
    print(json.dumps({k:result[k] for k in ('study','profile','pilot_children','timed_children','complete_cells')},indent=2))


if __name__=='__main__':
    main()
