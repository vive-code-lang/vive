#!/usr/bin/env python3
"""Count instructions in one prepared ordering call or owned string edit."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from prepare import HERE, REPO, SOURCES, prepare

PANELS={row['panel']:pin for pin,row in SOURCES.items()}


def quick(kind, row):
    parts=row['name'].split('-')
    if kind=='endpoint':
        return parts[:3]==['4096','0','0']
    if kind=='text':
        return parts[:3] in (['410','0','1'],['6554','3','0'])
    return parts[:4]==['17','17','0','0'] or parts[:6]==['4096','4096','0','2','7','2048']


def observe(row, programs, frames, directory, marked):
    binary=programs[row['program']]
    argv=[binary,*row['argv']]
    if marked:
        dump=directory/(row['name']+'.callgrind')
        argv=['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(dump),*argv]
    with (directory/(row['name']+'.stderr')).open('wb') as stderr:
        actual=subprocess.run(argv,input=row['stdin'].encode(),stdout=subprocess.PIPE,stderr=stderr,check=True).stdout
    (directory/(row['name']+'.frame')).write_bytes(actual)
    if actual!=base64.b64decode(frames[row['frame']]):
        raise ValueError(f"{row['name']} changed the complete returned frame")
    result=dict(case=row['name'],argv=row['argv'],original_Ir=row['guest_instructions'],frame_bytes=len(actual))
    if marked:
        for line in reversed(dump.read_text(errors='replace').splitlines()):
            if line.startswith('totals:'):
                result['measured_Ir']=int(line.split()[1])
                break
        if not result.get('measured_Ir'):
            raise ValueError(f"{row['name']} produced no marked guest instructions")
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('panel',choices=PANELS)
    p.add_argument('--repo',type=Path,default=Path(os.environ.get('VIVE_BENCH_CHECKOUT',REPO)))
    p.add_argument('--cache',type=Path,default=Path('/tmp/vive-stdlib-scoped-rank'))
    p.add_argument('--artifacts',type=Path)
    p.add_argument('--issuer-core',type=Path,help='Prepared Core tree with the matching historical compiler and runtime')
    p.add_argument('--cc',default=os.environ.get('CC','clang-18'))
    p.add_argument('--cxx',default=os.environ.get('CXX','clang++-18'))
    p.add_argument('--rustc',default=os.environ.get('RUSTC'))
    p.add_argument('--lake',default=shutil.which('lake') or 'lake')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--case',action='append',help='Exact retained case and role from the regrade result.json')
    p.add_argument('--events',choices=('instructions','check','regrade'),default='instructions')
    p.add_argument('--placement',choices=('original','build'),default='original',help='Match the original argv[0] allocation or use the full build path')
    p.add_argument('--original',action='store_true')
    args=p.parse_args()
    pin=PANELS[args.panel]
    with lzma.open(HERE/'original.json.xz','rt') as f: original=json.load(f)
    rows=[r for r in original['records'] if r['panel']==args.panel]
    if args.case:
        known={r['name'] for r in rows}
        if set(args.case)-known:p.error('Unknown case for the selected historical source')
        rows=[r for r in rows if r['name'] in args.case]
    elif not args.original and args.events!='regrade':
        rows=[r for r in rows if quick(SOURCES[pin]['kind'],r)]
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix='vive-scoped-rank-')) as tmp:
        directory=Path(tmp);directory.mkdir(parents=True,exist_ok=True)
        if args.events=='regrade':
            values=[dict(case=r['name'],argv=r['argv'],original_Ir=r['guest_instructions'],frame_bytes=len(base64.b64decode(original['frames'][r['frame']]))) for r in rows]
        else:
            if not args.rustc and not (args.cache/'products'/pin).is_dir():
                args.rustc=subprocess.check_output(['rustup','which','--toolchain','1.88.0','rustc'],text=True).strip()
            args.cache=args.cache.resolve()
            args.cache.mkdir(parents=True,exist_ok=True)
            built=prepare(args,pin)
            programs={name:built/name for name in SOURCES[pin]['argv0_bytes']}
            if SOURCES[pin]['kind']=='text':
                for n,case,spare in sorted({tuple(r['argv'][1:]) for r in rows}):
                    expected=next(r for r in rows if r['argv'][1:]==[n,case,spare])
                    for arm in ('rust','vive'):
                        frame=subprocess.check_output([programs['measure'],arm,n,case,spare])
                        if frame!=base64.b64decode(original['frames'][expected['frame']]):
                            raise ValueError(f'{n}-{case}-{spare}-{arm} changed the returned string or capacity')
            with TemporaryDirectory(prefix='vive-rank-',dir='/tmp') as tmp:
                if args.placement=='original':
                    for name,size in SOURCES[pin]['argv0_bytes'].items():
                        parent=Path(tmp)/('p'*(size-len(tmp.encode())-len(name.encode())-2))
                        parent.mkdir(exist_ok=True)
                        path=parent/name
                        path.symlink_to(programs[name])
                        programs[name]=path
                with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                    values=list(pool.map(lambda r:observe(r,programs,original['frames'],directory,args.events=='instructions'),rows))
        data=dict(panel=args.panel,placement=args.placement,source=SOURCES[pin]['source'],scope=original['panels'][args.panel].get('scope',original['panels'][args.panel].get('metric')),rows=values)
        (directory/'result.json').write_text(json.dumps(data,indent=2)+'\n')
        print(json.dumps({'panel':args.panel,'records':len(values),'events':args.events}))


if __name__=='__main__':
    main()
