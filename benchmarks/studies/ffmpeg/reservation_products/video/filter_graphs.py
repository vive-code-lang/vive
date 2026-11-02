# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Registered AVFilter graph clocks and marked guest instructions for Stack, Tile and Untile."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from model import Job
from reservation_products import Study
from run import Products, execute


def shapes(family, instructions=False):
    if family=='stack':
        frames=4 if instructions else 16
        return [(f'{op}-{fmt}-{w}',[op,fmt,str(w),str(h),str(frames)],frames,'frame')
                for op in ('hstack','vstack','xstack') for fmt in ('rgb24','yuv420p')
                for w,h in ((320,180),(1280,720))]
    if family=='tile':
        groups=2 if instructions else 8
        return [(f'{fmt}-{w}-g{grid}-keep{keep}',[fmt,str(w),str(h),str(grid),str(keep),str(groups)],groups,'mosaic')
                for fmt in ('rgb24','yuv420p') for w,h,grid,keep in ((160,96,2,0),(320,180,4,0),(160,96,2,1))]
    frames=5 if instructions else 16
    return [(f'{fmt}-{w}-g{grid}',[fmt,str(w),str(h),str(grid),str(frames)],frames*grid*grid,'tile')
            for fmt in ('rgb24','yuv420p') for w,h in ((320,192),(1280,720)) for grid in (2,4)]


def read(path,units):
    counts=list(map(int,path.read_text().split()))
    if len(counts) not in (4,5) or counts[-4]!=units or counts[-3]<=0:
        raise ValueError('The registered graph returned an incomplete frame, mosaic or tile interval')
    return counts


def jobs(study,products,work):
    cases=[]
    for name,args,units,unit in shapes(study.id):
        if products.requested_jobs and name not in products.requested_jobs:
            continue
        commands={arm:[study.exe(products,arm),*args] for arm in study.manifest['arms']}
        qualification={arm:[exe.with_name('verify') if exe.with_name('verify').is_file() else exe,*args]
                       for arm,(exe,*_) in commands.items()}
        def witness(path,n=units): return read(path,n)[:-2]
        def measured(path,n=units):
            result=read(path,n)
            return {'operation_ns':result[-1],'operation_cpu_ns':result[-2],'output_bytes':result[-3]}
        cases.append(Job(name,commands,witness,units,unit,measured,qualification=qualification))
    return cases


def instructions(family,programs,output,cpu,cc,cases):
    from reservation_products.video.observe import host
    metadata=host(cpu,cc);os.sched_setaffinity(0,{cpu});report={'host':metadata,'family':family,'jobs':[]}
    output.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='vive-graph-ir-') as tmp:
        folder=Path(tmp);observation=folder/'result'
        for name,args,units,unit in cases:
            reference=None;arms={}
            for arm,program in programs.items():
                verify=program.with_name('verify')
                execute([verify if verify.is_file() else program,*args],observation);baseline=read(observation,units)[:-2]
                if reference is None: reference=baseline
                elif baseline!=reference:raise ValueError(f'{arm}/{name} changed the graph output')
                data=folder/'callgrind.out'
                command=['valgrind','--tool=callgrind','--collect-atstart=no','--cache-sim=no','--branch-sim=no',
                         '--callgrind-out-file='+str(data),'--log-file='+str(folder/'valgrind.log'),program,*args]
                usage=execute(command,observation)
                if read(observation,units)[:-2]!=reference:
                    raise ValueError('Instrumentation changed the registered output witness')
                ir=int(next(line.split(':',1)[1] for line in data.read_text().splitlines() if line.startswith('summary:')).strip())
                if ir<=0:raise ValueError('The marked AVFilter region collected no guest instructions')
                (output/(name+'-'+arm+'.callgrind.gz')).write_bytes(gzip.compress(data.read_bytes(),mtime=0))
                arms[arm]={'guest_instructions':ir,'guest_instructions_per_unit':ir/units,'process':usage}
            report['jobs'].append({'job':name,'units':units,'unit':unit,'complete_output':reference,'arms':arms})
    (output/'report.json').write_text(json.dumps(report,indent=2)+'\n')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('family',choices=('stack','tile','untile'));p.add_argument('mode',choices=('clock','instructions'))
    p.add_argument('--program',action='append',default=[],metavar='ARM=RESIDENT')
    p.add_argument('--cache',type=Path);p.add_argument('--cpu',type=int,required=True)
    p.add_argument('--cc',default='clang-18');p.add_argument('--rounds',type=int,default=8)
    p.add_argument('--seed',type=int,action='append');p.add_argument('--artifacts',type=Path,required=True)
    selection=p.add_mutually_exclusive_group()
    selection.add_argument('--full',action='store_true',help='run every original graph geometry')
    selection.add_argument('--job',action='append',default=[],metavar='NAME',help='run a named graph geometry; repeat for several')
    a=p.parse_args();directory=HERE/a.family;manifest=json.loads((directory/'study.json').read_text())
    study=Study(directory,manifest)
    if a.program: programs={n:Path(v).resolve() for n,v in (x.split('=',1) for x in a.program)}
    elif a.cache: programs={n:study.output(a.cache)/v for n,v in manifest['arms'].items()}
    else: p.error('supply --cache for source-built products or --program for the original resident programs')
    cases=shapes(a.family,a.mode=='instructions')
    by_name={case[0]:case for case in cases}
    if unknown:=set(a.job)-by_name.keys():
        p.error(f'unknown {a.family} jobs: {sorted(unknown)}. Choose from {list(by_name)}')
    if a.mode=='instructions':
        selected=a.job or ([] if a.full else manifest.get('default_instruction_jobs',[]))
        if selected:
            cases=[by_name[name] for name in dict.fromkeys(selected)]
        instructions(a.family,programs,a.artifacts,a.cpu,a.cc,cases);return
    from reservation_products.video.observe import observe
    a.artifacts.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='vive-graph-clocks-') as tmp:
        folder=Path(tmp);manifest['arms']={n:n+'/registered' for n in programs}
        for n,exe in programs.items():
            arm=study.output(folder)/n;arm.mkdir(parents=True,exist_ok=True)
            (arm/'registered').symlink_to(exe)
            if exe.with_name('verify').is_file():(arm/'verify').symlink_to(exe.with_name('verify'))
            (arm/'product.json').write_text(json.dumps({'arm':n,'program':str(exe),'filter':a.family}))
        products=Products(folder,{}, {},None,a.job,all_jobs=a.full)
        seeds=a.seed or [8911,31891]
        for seed in seeds:
            a.seed=seed
            report=observe(study,products,folder,a)
            (a.artifacts/(str(seed)+'.json')).write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    main()
