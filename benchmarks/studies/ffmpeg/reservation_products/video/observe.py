#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run balanced, sibling-observed video product cohorts through the registered Job definitions."""
import argparse
import json
import os
from pathlib import Path
import random
import sys
import tempfile
import zlib

HERE=Path(__file__).resolve().parent
FFMPEG=HERE.parents[1]
sys.path.insert(0,str(FFMPEG))
from model import Job
from run import Products,execute
from reservation_products import Study
from reservation_products.video.receiver import jobs
sys.path.insert(0,str(FFMPEG/'video'))
from host import activity,host,idle_enough,ticks


def observe(study,products,folder,args):
    metadata=host(args.cpu,args.cc)
    if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
    records=[]
    for job in jobs(study,products,folder):
        arms=list(job.commands);reference=None;qualified={};files={}
        sources={path:path.read_bytes() for path in set((job.stdin_files or {}).values())}
        inputs={arm:sources[path] for arm,path in (job.stdin_files or {}).items()}
        for arm in arms:
            stream=folder/(job.name+'-'+arm+'.out');files[arm]=stream
            stdin=inputs.get(arm)
            first=execute((job.qualification or job.commands)[arm],stream,stdin)
            output=job.output_files[arm] if job.output_files else stream
            witness=job.observe(output)
            if reference is None:reference=witness
            elif witness!=reference:raise ValueError(f'{study.id}/{job.name}/{arm} differs from {arms[0]}')
            body=output.read_bytes();qualified[arm]={'observed_bytes':len(body),'observed_crc32':f'{zlib.crc32(body):08x}','child':first}
        if args.rounds:
            for arm in arms:
                execute(job.commands[arm],Path(os.devnull) if job.discard_timed_stdout else files[arm],inputs.get(arm))
        groups=[];admitted=0;order=list(arms);random.Random(args.seed).shuffle(order)
        while admitted<args.rounds:
            step=(admitted//2)%len(order);rotation=order[step:]+order[:step]
            if admitted%2:rotation=rotation[::-1]
            before=ticks(metadata.get('siblings',[]));samples={}
            for arm in rotation:
                out=Path(os.devnull) if job.discard_timed_stdout else files[arm]
                result=execute(job.commands[arm],out,inputs.get(arm))
                if job.inner_timer:result.update(job.inner_timer(out))
                samples[arm]=result
            sibling=activity(before,ticks(metadata.get('siblings',[])))
            accepted=idle_enough(sibling,.90);groups.append({'round':admitted,'order':rotation,'accepted':accepted,'siblings':sibling,'samples':samples})
            if accepted:admitted+=1
            if len(groups)>args.rounds*5+8:raise RuntimeError('parked sibling was active across retries')
        records.append({'job':job.name,'units':job.units,'unit':job.unit,'qualification':qualified,'groups':groups})
        print(study.id,job.name,'qualified',len(arms),'arms',flush=True)
    return {'family':study.id,'seed':args.seed,'rounds':args.rounds,'host':metadata,'products':products.used,'jobs':records}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('family');p.add_argument('--cache',type=Path,required=True);p.add_argument('--sources',type=Path);p.add_argument('--inputs',type=Path);p.add_argument('--artifacts',type=Path,required=True);p.add_argument('--cpu',type=int);p.add_argument('--cc',default='clang-18');p.add_argument('--rounds',type=int,default=8);p.add_argument('--seed',type=int,default=8911);p.add_argument('--job',action='append',default=[]);a=p.parse_args()
    folder=HERE/a.family;study=Study(folder,json.loads((folder/'study.json').read_text()));inputs={k:Path(v) for k,v in json.loads(a.inputs.read_text()).items()} if a.inputs else {};products=Products(a.cache.resolve(),{},inputs,a.sources,a.job)
    a.artifacts.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='vive-video-cases-') as temporary:report=observe(study,products,Path(temporary),a)
    (a.artifacts/'report.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
