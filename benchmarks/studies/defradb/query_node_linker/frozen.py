#!/usr/bin/env python3
"""Run both frozen Core policy exports inside the same Rust76 query node."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from products import DEFRADB, VIVE, build_arm, git_archive, issuer_lock, source_checkout
from benchmarks.run_study import load_script
from run import ORIGINAL, plan, run_cases, save

PINS = {'before':'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
        'after':'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
ARMS = ('rust','before-rust','after-rust','before-c','after-c')
PAIRS = (('after-c','before-c'),('after-rust','before-rust'),('after-c','rust'),
         ('after-rust','rust'),('after-c','after-rust'))
MODES = ('node','trace','audit')


def providers(args, original):
    base = args.cache/'frozen-node'
    if all((base/arm/mode).is_file() for arm in ARMS for mode in MODES):
        return base
    roots = {}
    for name, pin in PINS.items():
        path = args.cache/'providers'/name
        with issuer_lock(path):
            if not (path/'core/lean-toolchain').is_file():
                git_archive(args.repo, pin, path, 'core', 'ports/defradb')
            tools = (getattr(args,name) or path/'core')/'.lake/build/bin'
            if not all((tools/key).is_file() for key in ('nativeC','nativeRust')):
                subprocess.run([args.lake,'build','nativeC','nativeRust'], cwd=tools.parents[2], check=True,
                               env=os.environ | {'LEAN_NUM_THREADS':str(args.jobs)})
        roots[name] = (path, tools)
    with issuer_lock(base):
        if not (base/'prepared').exists():
            source = source_checkout(args.repo,args.cache)
            original_ports = source/'ports/defradb'
            with TemporaryDirectory(dir=args.cache) as tmp:
                staged = Path(tmp)/'nodes'
                staged.mkdir()
                run = original.command_runner(staged)
                for arm in ARMS:
                    client = staged/arm/'source'
                    git_archive(args.defradb, DEFRADB, client)
                    original.reference_tests(client, original_ports)
                    examples = client/'crates/query/examples'
                    examples.mkdir(exist_ok=True)
                    shutil.copyfile(original_ports/'bench/query_policy/node.rs', examples/'vive_query_policy.rs')
                    if arm!='rust':
                        name, target = arm.split('-')
                        path, tools = roots[name]
                        ports = path/'ports/defradb'
                        provider=load_script('policy_'+name, ports/'bench/query_policy/prepare.py')
                        provider.scalar_policy(client,ports,tools/'nativeRust',run)
                        if target=='c':
                            provider.native_policy(client,ports,path/'core',tools/'nativeC',args.cc,args.ar,run)
                (staged/'prepared').write_text(DEFRADB+'\n')
                staged.rename(base)
        with ThreadPoolExecutor(max_workers=min(2,args.jobs)) as pool:
            list(pool.map(lambda arm: build_arm(args,base,arm,max(1,args.jobs//2),MODES), ARMS))
    return base


def main(default_output):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,default=Path(os.environ.get('VIVE_BENCH_CHECKOUT',Path(__file__).resolve().parents[4])))
    p.add_argument('--defradb',type=Path,default=os.environ.get('VIVE_BENCH_DEFRADB_RUST'))
    p.add_argument('--before',type=Path,help='Matching pre-unification Core tool directory')
    p.add_argument('--after',type=Path,help='Matching post-unification Core tool directory')
    p.add_argument('--cache',type=Path,default=Path('/tmp/vive-rust76-query-nodes'))
    p.add_argument('--artifacts',type=Path)
    p.add_argument('--toolchain',type=Path)
    p.add_argument('--cargo-home',type=Path,default=Path(os.environ.get('CARGO_HOME',Path.home()/'.cargo')))
    p.add_argument('--lake',default=shutil.which('lake') or 'lake')
    p.add_argument('--cc',type=Path,default=Path('/usr/bin/clang-18'))
    p.add_argument('--ar',type=Path,default=Path('/usr/bin/llvm-ar-18'))
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--events',choices=('build','check','elapsed'),default='elapsed')
    p.add_argument('--case',action='append')
    p.add_argument('--all-cases',action='store_true')
    p.add_argument('--blocks',type=int,default=2)
    p.add_argument('--seed',type=int,default=20261102)
    p.add_argument('--cpu',type=int)
    args=p.parse_args()
    args.artifacts = args.artifacts or default_output
    args.cache.mkdir(parents=True,exist_ok=True)
    source=source_checkout(args.repo,args.cache)
    bench=source/'ports/defradb/bench/query_policy'
    old=load_script('stock_node_sources', bench/'prepare.py')
    check=load_script('stock_node_oracle', bench/'check.py')
    cached=all((args.cache/'frozen-node'/arm/mode).is_file() for arm in ARMS for mode in MODES)
    if not args.toolchain and not cached:
        rustc=subprocess.check_output(['rustup','which','--toolchain','1.99.1','rustc'],text=True).strip()
        args.toolchain=Path(rustc).parents[1]
    if not args.defradb and not (args.cache/'frozen-node/prepared').exists():
        p.error('Pass --defradb or set VIVE_BENCH_DEFRADB_RUST to the original Git source')
    base=providers(args,old)
    args.artifacts.mkdir(parents=True,exist_ok=True)
    data=dict(defradb=DEFRADB,core=PINS,product_bytes={arm:{mode:(base/arm/mode).stat().st_size for mode in MODES} for arm in ARMS})
    if args.events!='build':
        cases=args.case or (list(check.CASES) if args.all_cases else ['offset_page','exhausted_offset'])
        if set(cases)-set(check.CASES):
            p.error('Unknown registered node case')
        groups=None
        if args.events=='elapsed':
            if not 2<=args.blocks<=30:
                p.error('Select two to thirty balanced blocks')
            with gzip.open(ORIGINAL,'rt') as f:
                groups=plan(json.load(f)['plan'],cases,args.blocks,args.seed,False,arms=ARMS)
        data.update(run_cases(base,check,cases,ARMS,args.artifacts,args.cpu,groups,args.seed,PAIRS,()))
    save(args.artifacts,'result.json',data)
    print(json.dumps({k:data[k] for k in ('groups','children','validated') if k in data}))


if __name__=='__main__':
    with TemporaryDirectory(prefix='vive-rust76-frozen-') as tmp:
        main(Path(tmp))
