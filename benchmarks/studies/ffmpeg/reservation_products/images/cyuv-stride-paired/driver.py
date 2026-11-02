"""Run the original six-policy same-process CYUV registration and its pointer null controls."""
from functools import partial
from pathlib import Path
import copy
import json
import os
import shutil
import sys

from model import Job
from reservation_products import studies
from reservation_products.prepare import stage
from reservation_products.sdk import command
from reservation_products.images.linked_client import link

HERE = Path(__file__).resolve().parent


def build(study,args):
    foundation = studies()['cyuv-stride']
    stage(foundation,args.repo,args.sources)
    root = foundation.output(args.cache)
    if not (root/'runs-ship/frame').is_file():
        base_args = copy.copy(args)
        base_args.arm = []
        foundation.driver().build(foundation,base_args)
    output = study.output(args.cache)
    output.mkdir(parents=True,exist_ok=True)
    log = output/'build.log'
    source = output/'paired.c'
    shutil.copy2(foundation.directory/'frame-bench.c',source)
    command(['git','apply',HERE/'same-process.patch'],output,log,os.environ | {'GIT_CEILING_DIRECTORIES':str(output.parent)})
    plane = root/'roots/plane/plane.o'
    sdk = root/'sdk/build'
    project = study.source(args.sources,'port')
    vendor = root/'provider'
    registered = root/'registered/components/libavcodec/cyuv.o'
    for cohort in args.arm or study.manifest['arms']:
        actor = output/cohort
        actor.mkdir(exist_ok=True)
        link(project,sdk,source,actor/'paired',log,[registered,plane],[vendor/'libvive_cyuv.a','-ldl'],('-std=gnu11','-O3'))
        for role,version in study.manifest['transitions'][cohort].items():
            rust = root/'roots'/version
            command([args.tools.get('rustc','rustc'),'--edition=2021','-Awarnings','-Cpanic=abort','-Copt-level=3',
                     '-Ctarget-cpu=native',rust/'lib.rs','--crate-type=cdylib','-o',actor/(role+'.so')],rust,log)
        command([args.tools.get('cxx','clang++-18'),'-shared',root/'roots/cpp/disjoint.o',root/'roots/cpp/relation.o',
                 '-o',actor/'cpp.so'],actor,log)
        command([args.cc,'-std=c11','-O3','-march=native','-fPIC','-shared','-I',args.core/'runtime',
                 vendor/'vive_cyuv_disjoint.c','-o',actor/'native-c.so'],actor,log)


def observation(expected,path):
    x = json.loads(path.read_text())
    if x['pixel_bytes']!=expected or x['blocks']!=1 or x['policies']!=6:
        raise ValueError('the one-process qualification changed its pixels or six-policy history')
    return expected


def jobs(study,products,work):
    foundation = studies()['cyuv-stride']
    port = study.source(products.sources,'port')/'ports/ffmpeg/cyuv'
    make = foundation.driver().local('fixtures').fixtures
    counts = study.manifest['counts']
    if 'counts' in products.inputs:
        counts = json.loads(products.inputs['counts'].read_text())
    result = []
    for key,codec,fmt,width,height,packet,golden in make(port,work/'media'):
        if codec!='cyuv' or height not in ((8,128,512,4096) if fmt=='planar' else (8,4096)):
            continue
        for cohort in study.manifest['arms']:
            actor = study.exe(products,cohort)
            libraries = [actor.parent/(role+'.so') for role in ('parent','ship','cpp','native-c')]
            if cohort+'-libraries' in products.inputs:
                lib = products.inputs[cohort+'-libraries']
                libraries = [lib/role/'native/impl.so' for role in ('parent','ship','cpp','native-c')]
            for shared in (False,True):
                name = cohort+'-'+key+('-shared' if shared else '-separate')
                prefix = [sys.executable,HERE/'observe.py',actor,codec,width,height,int(shared)]
                reps,blocks = counts['reps'][str(height)],counts['blocks']
                commands = {cohort:[*prefix,reps,blocks,packet,golden,*libraries]}
                proof = {cohort:[*prefix,4,1,packet,golden,*libraries]}
                result.append(Job(name,commands,partial(observation,golden.stat().st_size),reps*blocks*6,
                                  'registered frame',qualification=proof,inner_timer=lambda p:json.loads(p.read_text())))
    return result
