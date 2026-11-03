#!/usr/bin/env python3
"""Run the actual Rust76 node policy treatments at their original fresh/initialized boundary."""
import argparse
from contextlib import nullcontext
from datetime import datetime,timezone
import gzip
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
from tempfile import TemporaryDirectory

from grade import CONTRASTS, PHASES, REVIEWER_CONTRASTS, compare, qualify
from products import ARMS, DEFRADB, MODES, TOOLS, VIVE, prepare, source_checkout
from benchmarks.run_study import load_script
from symbols import inspect

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE/'original.json.gz'


def plan(original, cases, blocks, seed, original_size, arms=ARMS):
    if arms==ARMS and original_size and seed==original['seed']:
        return [group for group in original['groups'] if group['case'] in cases and group['block']<blocks]
    reps = {(g['case'],g['phase']):g['repetitions'] for g in original['groups']}
    cells = [(case,phase) for case in cases for phase in PHASES]
    rng = random.Random(seed)
    groups = []
    for start in range(0,blocks,10):
        orders = {}
        for cell in cells:
            names = rng.sample(arms,len(arms))
            forward = [tuple(names[(i+j)%5] for j in (0,1,4,2,3)) for i in range(5)]
            orders[cell] = rng.sample(forward+[order[::-1] for order in forward],10)
        for offset in range(min(10,blocks-start)):
            for case,phase in rng.sample(cells,len(cells)):
                n = reps[case,phase]
                groups.append(dict(case=case,phase=phase,block=start+offset,arms=orders[case,phase][offset],
                                   repetitions=n if original_size else max(1,n//32)))
    return groups


def invoke(base, arm, mode, case, phase, n):
    argv = [base/arm/mode,case,phase,str(n)]
    if mode=='trace':
        argv.append('trace')
    start = datetime.now(timezone.utc).isoformat()
    with subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True) as child:
        affinity = sorted(os.sched_getaffinity(child.pid))
        stdout,stderr = child.communicate(timeout=300)
        if child.returncode:
            raise RuntimeError(f'{arm}/{mode} {case}/{phase}: {stderr}')
        return dict(arm=arm,mode=mode,argv=['$PRODUCTS/'+arm+'/'+mode,*argv[1:]],pid=child.pid,exit=child.returncode,
                    started=start,ended=datetime.now(timezone.utc).isoformat(),affinity=affinity,result=json.loads(stdout))


def save(directory, name, value):
    (directory/name).write_text(json.dumps(value,separators=(',',':'))+'\n')



def run_cases(products, check, cases, arms, directory, cpu, groups, seed,
              contrasts=CONTRASTS, reviewer_contrasts=REVIEWER_CONTRASTS):
    if cpu is not None:
        os.sched_setaffinity(0,{cpu})
    validation=[invoke(products,arm,mode,case,phase,1) for case in cases for phase in PHASES
                for mode in ('node','trace','audit') for arm in arms]
    result=dict(allocations=qualify(check,validation),validated=len(validation))
    with gzip.open(directory/'validation.jsonl.gz','wt') as stream:
        for record in validation:
            stream.write(json.dumps(record,separators=(',',':'))+'\n')
    if groups is None:
        return result
    save(directory,'plan.json',dict(seed=seed,groups=groups))
    rows=[]
    with (directory/'children.jsonl').open('w') as output:
        for group in groups:
            for position,arm in enumerate(group['arms']):
                row=invoke(products,arm,'node',group['case'],group['phase'],group['repetitions'])
                row.update(position=position,block=group['block'])
                output.write(json.dumps(row,separators=(',',':'))+'\n')
                rows.append(row)
    result.update(compare(groups,rows,check,cpu=cpu,arms=arms,contrasts=contrasts,reviewer_contrasts=reviewer_contrasts))
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--events', choices=('elapsed','build','check','symbols','regrade'),default='elapsed')
    parser.add_argument('--original',action='store_true',help='all 12 complete queries and the original 30-block repetition grid')
    parser.add_argument('--case',action='append')
    parser.add_argument('--blocks',type=int)
    parser.add_argument('--seed',type=int,default=20261026)
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--cache',type=Path,default=Path('/tmp/vive-rust76-query-link'))
    parser.add_argument('--artifacts',type=Path)
    parser.add_argument('--repo',type=Path,default=Path(os.environ.get('VIVE_BENCH_CHECKOUT',TOOLS)))
    parser.add_argument('--defradb',type=Path,default=os.environ.get('VIVE_BENCH_DEFRADB_RUST'))
    parser.add_argument('--issuer-core',type=Path)
    parser.add_argument('--lake',default=shutil.which('lake') or 'lake')
    parser.add_argument('--toolchain',type=Path,default=os.environ.get('VIVE_BENCH_RUST_TOOLCHAIN'))
    parser.add_argument('--cargo-home',type=Path,default=Path(os.environ.get('CARGO_HOME',Path.home()/'.cargo')))
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--cc',type=Path,default=Path(shutil.which('clang-18') or '/usr/bin/clang-18'))
    parser.add_argument('--ar',type=Path,default=Path(shutil.which('llvm-ar-18') or '/usr/bin/llvm-ar-18'))
    args = parser.parse_args()
    with gzip.open(ORIGINAL,'rt') as stream:
        original = json.load(stream)
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix='vive-node-clock-')) as tmp:
        directory = Path(tmp).resolve()
        directory.mkdir(parents=True,exist_ok=True)
        if args.events=='regrade':
            oracle_file=directory/'original-query-oracle.py'
            oracle_file.write_bytes(subprocess.check_output(['git','-C',args.repo,'show',VIVE+':ports/defradb/bench/query_policy/check.py']))
            check = load_script('defradb_query_oracle', oracle_file)
            for row in original['validation']:
                result = row['result']
                if 'trace_ref' in result:
                    result['observation'] = original['traces'][result.pop('trace_ref')]
            data = compare(original['plan']['groups'],original['children'],check,cpu=original['completion']['cpu'])
            data.update(allocations=qualify(check,original['validation']),validated=len(original['validation']),code=original['code'])
        else:
            source = source_checkout(args.repo,args.cache)
            check = load_script('defradb_query_oracle', source/'ports/defradb/bench/query_policy/check.py')
            cases = args.case or (list(check.CASES) if args.original else ['offset_page','exhausted_offset'])
            if not set(cases)<=set(check.CASES):
                parser.error('unknown registered node case')
            cached = all((args.cache/'node'/arm/mode).is_file() for arm in ARMS for mode in MODES)
            if not args.toolchain and not cached:
                compiler=Path(subprocess.check_output(['rustup','which','--toolchain','1.99.1','rustc'],text=True).strip())
                args.toolchain=compiler.parent.parent
            if not args.defradb and not (args.cache/'node/prepared').exists():
                parser.error('Pass --defradb /path/to/DefraDB-Rust-Git or set VIVE_BENCH_DEFRADB_RUST')
            products = prepare(args,source)
            data = dict(vive=VIVE,defradb=DEFRADB,product_bytes={arm:{mode:(products/arm/mode).stat().st_size for mode in MODES}
                                                                  for arm in ARMS})
            if args.events=='symbols':
                data['code'] = inspect(products,directory/'assembly')
            if args.events in ('check','elapsed'):
                groups=None
                if args.events=='elapsed':
                    blocks=args.blocks or (30 if args.original else 2)
                    if not 2<=blocks<=30:
                        parser.error('Select two to thirty balanced blocks')
                    groups=plan(original['plan'],cases,blocks,args.seed,args.original)
                data.update(run_cases(products,check,cases,ARMS,directory,args.cpu,groups,args.seed))
        save(directory,'result.json',data)
        print(json.dumps({k:data[k] for k in ('groups','children','validated') if k in data}))


if __name__ == '__main__':
    main()
