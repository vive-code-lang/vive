"""Replay the original both-end deque allocation, capacity and ownership records."""
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PERFORMANCE = HERE/'source/performance'
ISSUER = '941042fba85e33f7236c38ab817157e5b30e6892'
STUDY = 'stdlib-two-buffer-deque-heap'
CAPACITIES = ('initial_caps', 'peak_caps', 'close_caps')
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(PERFORMANCE))
from benchmarks.studies.core.footprints.objects import issuer_source
from oracle import expected


def prepared(args):
    if args.products:
        return args.products.resolve(), True
    core = (args.core or issuer_source('deque', ISSUER, args.cache/'issuers', args.repo)).resolve()
    native = core/'.lake/build/bin/nativeC'
    if not native.is_file():
        subprocess.run([args.lake,'build','nativeC'],cwd=core,check=True)
    env = os.environ | {'CC':args.cc, 'CXX':args.cxx, 'RUSTC':args.rustc,
                        'RUSTUP_TOOLCHAIN':os.environ.get('RUSTUP_TOOLCHAIN','1.95.0')}
    tools = {name:[shutil.which(tool),subprocess.check_output([tool,'--version'],text=True,env=env)]
             for name, tool in (('cc',args.cc),('cxx',args.cxx),('rustc',args.rustc))}
    inputs = sorted(path for folder in (HERE/'source',core/'std',core/'runtime')
                    for path in folder.rglob('*') if path.is_file() and '__pycache__' not in path.parts)
    recipe = {'issuer':ISSUER,'native':str(native),'native_mtime':native.stat().st_mtime_ns,'tools':tools,
              'inputs':[[str(path),path.stat().st_mtime_ns] for path in inputs]}
    builds = args.cache/'products'
    builds.mkdir(parents=True,exist_ok=True)
    for receipt in builds.glob('*/recipe.json'):
        if json.loads(receipt.read_text()) == recipe:
            return receipt.parent/'native', True
    build = Path(tempfile.mkdtemp(prefix='source-',dir=builds))/'native'
    subprocess.run([sys.executable,PERFORMANCE/'prepare.py','--core',core,'--native-c',native,
                    '--out',build,'--source-revision',ISSUER],env=env,check=True)
    pending = build.parent/'recipe.tmp'
    pending.write_text(json.dumps(recipe))
    pending.replace(build.parent/'recipe.json')
    return build, False


def field(value):
    return value if value == 'unavailable' else json.loads(value)


def replay(args):
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    if args.regrade:
        with gzip.open(HERE/'history/observations.json.gz','rt') as stream:
            build = json.load(stream)
        captured = {(r['kind'],r['n'],r['mode'],r['arm']):r for r in build['observations']}
        reused = None
    else:
        programs, reused = prepared(args)
        build = json.loads((programs/'environment.json').read_text())
    if build['source_revision'] != ISSUER:
        raise ValueError(f"expected {ISSUER}, found {build['source_revision']}")
    with (HERE/'history/allocations.tsv').open() as stream:
        records = list(csv.DictReader(stream,delimiter='\t'))
    selected = [r for r in records if args.full or args.regrade or r['n']=='1025' or (r['n']=='0' and r['mode']=='0')]
    metrics = list(records[0])[4:]
    rows, orders, differences = [], {}, []
    owner_ids = 0
    for old in selected:
        kind, n, mode, arm = old['kind'], int(old['n']), int(old['mode']), old['arm']
        if args.regrade:
            saved = captured[kind,n,mode,arm]
            actual = saved['observation'] | {'drops':build['owner_orders'].get(saved.get('owner_order'),[])}
        else:
            exe = programs/f'{kind}-{arm}-audit'
            actual = json.loads(subprocess.check_output([exe,str(n),str(mode)],text=True))
        model = expected(kind,n,mode)
        if any(actual[name] != model[name] for name in ('digest','drops','live_at_close')):
            raise ValueError(f'{kind} {n} mode {mode} {arm} changed the digest, release order or close state')
        attempts = n//4 if mode==3 else n+1
        if actual['allocations']!=actual['frees'] or actual['zero_alloc_pop_attempts']!=attempts:
            raise ValueError(f'{kind} {n} mode {mode} {arm} changed allocation balance or pop accounting')
        order = actual.pop('drops')
        owner_key = f'{n}/{mode}' if kind=='owners' else None
        if owner_key is not None:
            orders.setdefault(owner_key,order)
        owner_ids += len(order)
        if arm=='cpp':
            actual.update({name:'unavailable' for name in CAPACITIES})
        key = dict(kind=kind,n=n,mode=mode,arm=arm)
        for name in metrics:
            historical = field(old[name])
            if actual[name]!=historical:
                differences.append(key | {'field':name,'historical':historical,'fresh':actual[name]})
        rows.append(key | actual | {'owner_order':owner_key})
    profile = 'original-regrade' if args.regrade else 'full' if args.full else 'bounded'
    return {'study':STUDY,'profile':profile,'issuer':ISSUER,
            'prepared_products_reused':reused,'toolchains':{n:build[n].splitlines()[0] for n in ('cc','cxx','rustc')},
            'summary':{'rows':len(rows),'historical_fields':len(rows)*len(metrics),
                       'matching_historical_fields':len(rows)*len(metrics)-len(differences),
                       'checked_owner_ids':owner_ids,'distinct_owner_orders':len(orders),
                       'cpp_capacity_fields_unavailable':3*sum(row['arm']=='cpp' for row in rows)},
            'differences':differences,'rows':rows,'owner_orders':orders}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--full',action='store_true',help='run all 1,008 original allocation records')
    modes.add_argument('--regrade',action='store_true',help='regrade the 1,008 original recorded child outputs')
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--cache',type=Path,default=Path(tempfile.gettempdir())/'vive-two-buffer-deque')
    parser.add_argument('--core',type=Path,help='source-built 941042fba Core tree')
    parser.add_argument('--products',type=Path,help='reuse the original source-prepared native directory')
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--cc',default='clang-18')
    parser.add_argument('--cxx',default='clang++-18')
    parser.add_argument('--rustc',default='rustc')
    parser.add_argument('--lake',default='lake')
    parser.add_argument('--out',type=Path,help='save every field, output digest and owner release order')
    args=parser.parse_args()
    args.cache=args.cache.resolve()
    result=replay(args)
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        opener=gzip.open if args.out.suffix=='.gz' else open
        with opener(args.out,'wt') as stream:
            json.dump(result,stream,separators=(',',':'))
            stream.write('\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('rows','owner_orders')},indent=2))


if __name__=='__main__':
    main()
