"""Measure the 32-bit big-endian map with only the zero-bias implementation replaced."""
import argparse
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
from types import SimpleNamespace

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from archived import module
from pcm_roundtrip import api_observations
from run import execute
from provider_link import relink_provider

MAP = re.compile(r'^static inline bool vv_p_10\([^\n]+\) \{\n.*?(?=^static inline bool vv_p_11\()', re.MULTILINE | re.DOTALL)
CODECS = ('pcm_s32be','pcm_f32be','pcm_u32be','pcm_u16be')


def relink(previous, selected, core, dest, cc):
    name = 'pcm_codec_bytes'
    old = MAP.search((previous/'link'/(name+'.c')).read_text()).group()
    issued = (selected/'link'/(name+'.c')).read_text()
    current = MAP.search(issued).group()
    preserved = old.replace('vv_p_10(', 'pcm_previous_swap32(',1)
    hybrid = current.replace('{\n', '{\n  if (*a2 == 0) return pcm_previous_swap32(a0,a1,a2,a3);\n',1)
    source, obj, library = dest/(name+'.c'), dest/(name+'.o'), dest/'libvive_pcm_codec.a'
    source.write_text(issued.replace(current,preserved+'\n'+hybrid,1))
    subprocess.run([cc,'-std=c11','-O3','-fPIC','-I',core/'runtime','-c',source,'-o',obj],check=True)
    original = selected/'link'/library.name
    members = subprocess.check_output(['ar','t',original],text=True).splitlines()
    subprocess.run(['ar','rcs',library,*[obj if f==obj.name else selected/'link'/f for f in members]],check=True)
    sdk = selected/'vive'
    program = relink_provider(sdk, library, dest/'ffmpeg')
    return program, library


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('cache','sources','issuers','artifacts'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--cc',default='gcc')
    p.add_argument('--cpu',type=int,required=True)
    p.add_argument('--rounds',type=int,default=8)
    args=p.parse_args()
    os.sched_setaffinity(0,{args.cpu})
    root=args.cache.resolve()/'historical'
    prev,selected=root/'pcm-codecs-previous',root/'pcm-codecs-xor'
    dest=args.artifacts.resolve();dest.mkdir(parents=True)
    hybrid,library=relink(prev,selected,args.issuers.resolve()/'67502b058/core',dest,args.cc)
    sources=SimpleNamespace(sources=args.sources.resolve())
    original=module(sources,'pcm-codecs-xor','pcm/codec/bench.py')
    check=module(sources,'pcm-codecs-xor','pcm/codec/check.py')
    raw=original.source(dest,16*1024*1024)
    arms={'stock':selected/'stock/ffmpeg','previous':prev/'vive/ffmpeg',
          'checked':selected/'vive/ffmpeg','zero-bias-word':hybrid}
    api_source=sources.sources/'pcm-codecs-xor/ports/ffmpeg/pcm/api.c'
    client=check.client(selected/'vive',dest/'counterfactual-api',api_source,library)
    siblings=list(map(int,Path(f'/sys/devices/system/cpu/cpu{args.cpu}/topology/thread_siblings_list').read_text().strip().replace('-',',').split(',')))
    history=json.loads((HERE/'history.json').read_text())['xor']['cells']
    cases=[]
    for codec in CODECS:
        api=api_observations(check,{'zero-bias-word':client},codec,dest)
        fixture=dest/(codec+'.nut')
        original.run(arms['stock'],*original.COMMON,'-f','s16le','-ar','44100','-ac','2','-i',raw,
                     '-c:a',codec,'-flags:a','+bitexact','-f','nut',fixture)
        opts=[*original.COMMON,'-i',fixture,'-map','0:a','-c:a',codec,'-threads:a','1',
              '-flags:a','+bitexact','-fflags','+bitexact','-f','nut']
        cell=history[codec+'-16m']
        observed=None
        for arm,exe in arms.items():
            path=dest/(codec+'-'+arm+'.qualified')
            execute([exe,*opts,'pipe:1'],path)
            actual=path.read_bytes()
            if observed is None:observed=actual
            if actual!=observed or len(actual)!=cell['output_bytes']:
                raise ValueError(f'{arm} failed complete NUT equality for {codec}')
        for _ in range(4):
            for exe in arms.values():execute([exe,*opts,'/dev/null'],Path(os.devnull))
        samples=[];before=original.cpu_ticks(siblings)
        for block in range(args.rounds):
            order=list(arms);shift=block%len(order);order=order[shift:]+order[:shift]
            if block//len(order)%2:order.reverse()
            for arm in order:
                sample=execute([arms[arm],*opts,'/dev/null'],Path(os.devnull))
                samples.append({'arm':arm,'block':block,**sample})
        stock={s['block']:s['wall_ns'] for s in samples if s['arm']=='stock'}
        ratios={arm:median(s['wall_ns']/stock[s['block']] for s in samples if s['arm']==arm) for arm in arms}
        cases.append({'codec':codec,'input_bytes':fixture.stat().st_size,'output_bytes':len(observed),'api':api,
                      'samples':samples,'stock_relative':ratios,'cpu_before':before,'cpu_after':original.cpu_ticks(siblings)})
        print(codec,ratios,flush=True)
    (dest/'diagnosis.json').write_text(json.dumps({'cpu':args.cpu,'siblings':siblings,'rounds':args.rounds,'cases':cases},indent=2)+'\n')


if __name__=='__main__':
    main()
