"""Run the retained unequal-pitch AVFrame allocator against the registered CYUV decoder."""
from functools import partial
from pathlib import Path
import copy
import json
import os
import shutil
import subprocess
import sys

from model import Job
from reservation_products import studies
from reservation_products.prepare import stage
from reservation_products.sdk import command
from reservation_products.images.linked_client import link

HERE = Path(__file__).resolve().parent
POLICIES = ('parent','parent-B','ship','ship-B','cpp','native-c')


def build(study,args):
    foundation = studies()['cyuv-stride']
    paired = studies()['cyuv-stride-paired']
    stage(paired,args.repo,args.sources)
    prior = paired.output(args.cache)
    if not (prior/'runs/paired').is_file():
        base_args = copy.copy(args)
        base_args.arm = []
        paired.driver().build(paired,base_args)
    root = foundation.output(args.cache)
    output = study.output(args.cache)
    output.mkdir(parents=True,exist_ok=True)
    log = output/'build.log'
    shutil.copy2(prior/'paired.c',output/'paired.c')
    shutil.copy2(foundation.directory/'frame-bench.c',output/'stock.c')
    command(['git','apply',HERE/'allocator.patch'],output,log,os.environ | {'GIT_CEILING_DIRECTORIES':str(output.parent)})
    project = study.source(args.sources,'port')
    sdk = root/'sdk/build'
    registration = root/'registered/components/libavcodec/cyuv.o'
    plane = root/'roots/plane/plane.o'
    vendor = root/'provider/libvive_cyuv.a'
    cpp = args.tools.get('cxx','clang++-18')
    periodic = output/'periodic.o'
    bridge = root/'roots/cpp/disjoint.o'
    command([cpp,'-std=c++20','-O3','-march=native','-fPIC','-c',HERE/'periodic.cpp','-o',periodic],output,log)
    for role in args.arm or study.manifest['arms']:
        actor = output/role
        actor.mkdir(exist_ok=True)
        if role=='paired':
            for binary,flags in [('paired',()),('observed',('-DGRID_COUNTS',))]:
                link(project,sdk,output/'paired.c',actor/binary,log,[registration,plane],[vendor,'-ldl'],('-std=gnu11','-O3',*flags))
            for policy in ('parent','ship','native-c'):
                shutil.copy2(prior/'runs'/(policy+'.so'),actor/(policy+'.so'))
            command([cpp,'-shared',bridge,periodic,'-o',actor/'cpp.so'],actor,log)
            continue
        objects = [] if role=='stock' else [registration]
        if role in ('parent','ship'):
            revision = foundation.manifest['transitions']['runs'][role]
            objects.extend([plane,root/'roots'/revision/'disjoint.o'])
        if role=='cpp':
            objects.extend([plane,periodic,bridge])
        link(project,sdk,output/'stock.c',actor/'frame',log,objects,[] if role=='stock' else [vendor],('-std=gnu11','-O3'))


def grade(actors,libs,media,work):
    rows = []
    for key,(codec,fmt,w,h,pkt,gold) in media.items():
        if h not in (8,128,512,4096) or fmt=='raw' and h!=512:
            continue
        for ratio in (1,3,17,97,257) if fmt=='planar' else (97,):
            env = os.environ | {'VIVE_GRID_RATIO':str(ratio)}
            shape = list(map(str,[codec,w,h,1,2,1,pkt,gold]))
            lines = subprocess.check_output([actors['paired'].with_name('observed'),*shape,*libs],env=env,text=True).splitlines()
            for line in lines:
                block,arm,ns,reps,checked,size,pairs,unequal = map(int,line.split())
                expected = (12,8 if ratio!=1 else 0) if fmt=='planar' else (0,0)
                if (checked,size,pairs,unequal)!=(4,gold.stat().st_size,*expected):
                    raise ValueError(f'{key} pitch {ratio} changed the registered disjointness calls or active pixels')
                rows.append(dict(case=key,ratio=ratio,arm=POLICIES[arm],checked=checked,pairs=pairs,unequal=unequal))
            ns,reps,checked,size = map(int,subprocess.check_output([actors['stock'],*shape,'-'],env=env).split())
            if (checked,size)!=(4,gold.stat().st_size):
                raise ValueError(f'{key} pitch {ratio} changed the stock AVFrame result')
            rows.append(dict(case=key,ratio=ratio,arm='stock',checked=checked))
    receipt = dict(runs=len(rows),checks=sum(r['checked'] for r in rows),records=rows)
    (work/'allocator-qualification.json').write_text(json.dumps(receipt,indent=2)+'\n')


def observation(expected,path):
    if json.loads(path.read_text())['pixel_bytes']!=expected:
        raise ValueError('the allocator changed the complete decoded pixel extent')
    return expected


def jobs(study,products,work):
    foundation = studies()['cyuv-stride']
    port = study.source(products.sources,'port')/'ports/ffmpeg/cyuv'
    fixtures = foundation.driver().local('fixtures').fixtures(port,work/'media')
    media = {key:(codec,fmt,w,h,packet,golden) for key,codec,fmt,w,h,packet,golden in fixtures}
    actors = {a:study.exe(products,a) for a in study.manifest['arms']}
    libs = [actors['paired'].parent/(a+'.so') for a in ('parent','ship','cpp','native-c')]
    grade(actors,libs,media,work)
    counts = json.loads(products.inputs['counts'].read_text()) if 'counts' in products.inputs else study.manifest['counts']
    result = []
    for mode in ('paired','direct'):
        for cell in study.manifest[mode+'_cells']:
            key,ratio = cell.split('/')
            codec,fmt,w,h,packet,gold = media[key]
            shape = [codec,w,h,1]
            reps = counts[mode+'_reps'][str(h)]
            if mode=='paired':
                cmd = ['env','VIVE_GRID_RATIO='+ratio,sys.executable,HERE.parent/'cyuv-stride-paired/observe.py',actors['paired'],*shape]
                tail = [packet,gold,*libs]
                commands = {'paired':[*cmd,reps,counts['paired_blocks'],*tail]}
                proof = {'paired':[*cmd,4,1,*tail]}
                units = reps*counts['paired_blocks']*len(POLICIES)
            else:
                commands,proof = {},{}
                for arm,exe in actors.items():
                    if arm=='paired':
                        continue
                    cmd = [sys.executable,HERE/'direct.py',ratio,exe,*shape]
                    commands[arm] = [*cmd,reps,0,packet,gold,'-']
                    proof[arm] = [*cmd,2,1,packet,gold,'-']
                units = reps
            result.append(Job(mode+'-'+key+'-pitch-'+ratio,commands,partial(observation,gold.stat().st_size),units,
                              'registered frame',qualification=proof,inner_timer=lambda p:json.loads(p.read_text())))
    return result
