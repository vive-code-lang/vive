#!/usr/bin/env python3
"""Compare six registered transpose implementations with fixed visible frame geometry."""
import argparse
import csv
from datetime import datetime, timezone
import importlib.util
from itertools import pairwise
import json
import os
from pathlib import Path
import platform
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
DISPATCH = HERE.parent/'dispatch'
spec = importlib.util.spec_from_file_location('transpose_dispatch', DISPATCH/'compare.py')
first = importlib.util.module_from_spec(spec)
spec.loader.exec_module(first)
RESIDUAL = ('stock','packed','compact','compact-macro','compact-strip','compact-window')
MAINTAINED = ('stock','packed','maintained-plain','maintained-read','maintained-write','maintained-both')
WILLIAMS = (0,1,5,2,4,3)
TILE_STUDY_REF = '5ba1455500fbf9a50b4f0ddfac0b8647d1a47ff5'
PRODUCTION_REF = '1162154bc891b13998faf14e6df19abe87513bf7'


def apply_delta(source, patch):
    return subprocess.check_output(['patch','-s','-F','0','-o','-',str(source),str(HERE/'patches'/patch)])


def source_inputs(a,p):
    def study_source(path):
        relative = path.relative_to(ROOT).as_posix()
        return subprocess.check_output(['git', 'show', f'{TILE_STUDY_REF}:{relative}'], cwd=ROOT)

    inputs={'packed':study_source(DISPATCH/'packed.vive')}
    if a.family=='residual':
        inputs['compact']=study_source(HERE/'compact.vive')
        deltas=(('compact','compact-macro'),('compact-macro','compact-strip'),('compact-strip','compact-window'))
    else:
        inputs['maintained-write']=subprocess.check_output(['git','show',
            f'{PRODUCTION_REF}:ports/ffmpeg/transpose/transpose.vive'],cwd=ROOT)
        deltas=(('maintained-write','maintained-plain'),('maintained-plain','maintained-read'),
                ('maintained-write','maintained-both'))
    for name,text in inputs.items():
        first.save(p/(name+'.vive'),text)
    for old,new in deltas:
        first.save(p/(new+'.vive'),apply_delta(p/(old+'.vive'),new+'.patch'))


def prepare(a,out):
    p=out/'prepared'
    p.mkdir(parents=True,exist_ok=True)
    first.save(p/'bench.c',apply_delta(bench.HERE/'bench.c','bench-stride.patch'))
    source_inputs(a,p)
    builds={arm:(a.stock if arm=='stock' else a.candidate) for arm in ARMS}
    versions={label:subprocess.check_output([builds[arm]/'ffmpeg','-version'],text=True).splitlines()[:3]
              for label,arm in [('stock','stock'),('vive','packed')]}
    assert all(v[0].startswith('ffmpeg version 8.1.1 ') for v in versions.values())
    extras=bench.configurations(versions)
    assert '--enable-libvive-transpose' in extras
    sources={}
    links={}
    for arm,build in builds.items():
        obj=p/(arm+'.o')
        if arm!='stock':
            source=p/(arm+'.vive')
            c=p/(arm+'.c')
            export=[str(a.native_c),'export',str(source),'transpose_slice','vive_transpose_slice']
            first.save(c,subprocess.check_output(export))
            cc=[a.cc,'-std=c11','-O3','-fPIC','-I',str(a.runtime),'-c',str(c),'-o',str(obj)]
            subprocess.run(cc,check=True)
            symbols=first.nm(obj,'-g','--defined-only').splitlines()
            assert len(symbols)==1 and symbols[0].split()[-1].lstrip('_')=='vive_transpose_slice'
            sources[arm]=dict(export=export,cc=cc)
        reg=build/'libavfilter/vf_transpose.o'
        imports=[l.split()[-1].lstrip('_') for l in first.nm(reg,'-u').splitlines() if 'vive_' in l]
        assert imports==([] if arm=='stock' else ['vive_transpose_slice'])
        link=bench.client_link(build)
        i=link.index('ffprobe_g')
        mf=p/(arm+'.link-map')
        exe=p/(arm+'-graph')
        map_flags=[f'-Wl,-map,{mf}'] if sys.platform=='darwin' else [f'-Wl,-Map,{mf}','-Wl,--trace-symbol,vive_transpose_slice']
        args=[str(exe),*map_flags,'-std=c11','-O3','-I',str(build),'-I',str((build/'src').resolve()),str(p/'bench.c')]
        if arm!='stock':
            args.append(str(obj))
        link[i:i+1]=args
        proc=subprocess.run(link,cwd=build,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        provider=first.link_provider(mf,proc.stdout)
        assert provider==(None if arm=='stock' else str(obj)),(arm,provider)
        ndef=[l for l in first.nm(exe,'-g','--defined-only').splitlines() if l.split()[-1].lstrip('_')=='vive_transpose_slice']
        assert len(ndef)==(arm!='stock')
        links[arm]=dict(argv=link,working_directory=str(build),registered_object=str(reg),registered_imports=imports,
                        provider=provider)
    return dict(ffmpeg_pin=bench.FFMPEG_REVISION,checked_baseline=first.PIN,
                original_packed_cohort='7caa2bb5b22d988091ae6a1234f7f43556baf35a',
                compiler=first.CORE_PIN,versions=versions,added_candidate_options=extras,native=sources,links=links)


def command(out,arm,c,frames):
    fmt,(w,h),dr,pad=c
    return [str(out/'prepared'/(arm+'-graph')),fmt,str(w),str(h),dr,str(frames),str(pad)]


def qualify(out):
    unpadded={}
    records=[]
    for case in CASES:
        fmt,(w,h),dr,pad=case
        stock=None
        measured=None
        for arm in ARMS:
            proc=subprocess.run(command(out,arm,case,0),capture_output=True,check=True)
            assert len(proc.stdout)==2*bench.active_bytes((fmt,(w,h),dr))
            pitches=[list(map(int,l.split()[1:])) for l in proc.stderr.decode().splitlines() if l.startswith('PITCH ')]
            assert len(pitches)==(3 if fmt=='yuv420p' else 1) and all(v[0]==i for i,v in enumerate(pitches))
            if arm=='stock':
                stock,measured=proc.stdout,pitches
            else:
                assert proc.stdout==stock and measured==pitches,(arm,case)
        if fmt=='rgba' and (w,h)==(1280,720):
            if pad:
                data,pitch=unpadded[dr]
                assert stock==data and measured[0][2]==pitch[2] and measured[0][1]-pitch[1]==4*pad,case
            else:
                unpadded[dr]=stock,measured[0]
        records.append(dict(format=fmt,width=w,height=h,direction=dr,input_extra_pixels=pad,pitches=measured,
                            frames=2,visible_bytes=len(stock)))
    return dict(arms=ARMS,visible_bytes_per_arm=sum(c['visible_bytes'] for c in records),
                pitch_columns=['plane','observed_input_linesize_bytes','observed_output_linesize_bytes'],
                performance_driver_pixel_checks='Every arm compared full pixels, dimensions, format, SAR, PTS and duration. Padded RGBA cells also had identical visible bytes and output pitch to unpadded stock for that direction.',
                cases=records)


def order(rng):
    schedules={}
    for c in CASES:
        seq=[]
        for _ in range(2):
            labels=rng.sample(ARMS,6)
            runs=[tuple(labels[(s+i)%6] for i in WILLIAMS) for s in range(6)]
            rng.shuffle(runs)
            seq.extend(runs)
        assert all(sum(s[p]==a for s in seq)==2 for p in range(6) for a in ARMS)
        assert all(sum((a,b) in tuple(pairwise(s)) for s in seq)==2 for a in ARMS for b in ARMS if a!=b)
        schedules[c]=seq
    return schedules


def measure(out,admission,seed,clients):
    rng=random.Random(seed)
    positions=order(rng)
    times={c:[] for c in CASES}
    n=0
    pitches={c:r['pitches'][0][1:] for c,r in zip(CASES,admission['cases'])}
    start=datetime.now(timezone.utc).isoformat()
    startload=os.getloadavg()
    with (out/'samples.tsv').open('x',newline='') as f:
        wr=csv.writer(f,delimiter='\t',lineterminator='\n')
        wr.writerow(('sequence','block','within_block','arm','format','width','height','direction',
                     'input_extra_pixels','input_plane0_pitch','output_plane0_pitch','frames','elapsed_ns'))
        for b in range(12):
            for c in rng.sample(CASES,len(CASES)):
                fmt,(w,h),dr,pad=c
                frames=max(4,(4000000+w*h-1)//(w*h))
                batch={}
                for j,arm in enumerate(positions[c][b]):
                    ns=int(subprocess.check_output(command(clients,arm,c,frames)))
                    assert ns>0
                    wr.writerow((n,b,j,arm,fmt,w,h,dr,pad,*pitches[c],frames,ns))
                    f.flush()
                    batch[arm]=ns/frames
                    n+=1
                times[c].append(batch)
    finish=datetime.now(timezone.utc).isoformat()
    endload=os.getloadavg()
    cells=[]
    for c,r in times.items():
        fmt,(w,h),dr,pad=c
        ratios={f'{a}/{d}':first.quant([v[a]/v[d] for v in r]) for d in ARMS for a in ARMS[ARMS.index(d)+1:]}
        cells.append(dict(format=fmt,width=w,height=h,direction=dr,input_extra_pixels=pad,
                    input_plane0_pitch=pitches[c][0],output_plane0_pitch=pitches[c][1],
                    ms_frame={a:first.quant([v[a]/1e6 for v in r]) for a in ARMS},paired_ratios=ratios))
    print(start,finish,n,'rows',flush=True)
    return dict(start_utc=start,finish_utc=finish,seed=seed,blocks=12,row_count=n,
                platform=platform.platform(),processor=(subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip()
                if sys.platform=='darwin' else platform.processor() or platform.machine()),
                graph_threads=1,logical_cpus=os.cpu_count(),affinity=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None,load_before=startload,load_after=endload,
                cases=cells,method='Same-visible-geometry six-arm crossover. Two balanced six-block Williams designs per cell; all positions and immediate ordered predecessors twice per cell. Same warm graph and allocator as published. Inclusive paired IQR.')


def main():
    global ARMS,CASES,bench
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--family',choices=('residual','maintained'),required=True)
    p.add_argument('--stock',type=Path,required=True,help='pinned original FFmpeg build')
    p.add_argument('--candidate',type=Path,required=True,help='matching registered FFmpeg build with libvive-transpose enabled')
    p.add_argument('--native-c',type=Path,required=True)
    p.add_argument('--runtime',type=Path,required=True)
    p.add_argument('--cc',default='cc')
    p.add_argument('--out',type=Path,required=True,help='fresh output directory outside the published packet')
    p.add_argument('--admitted-from',type=Path,help='time the exact executables from a prior admission without rebuilding')
    p.add_argument('--measure',action='store_true',help='collect new process intervals after admission')
    p.add_argument('--seed',type=int,default=23908)
    a=p.parse_args()
    if sys.platform not in ('darwin','linux'):
        p.error('registered link verification supports macOS or Linux')
    a.stock,a.candidate,a.native_c,a.runtime=[v.resolve() for v in (a.stock,a.candidate,a.native_c,a.runtime)]
    out=a.out.resolve()
    clients=a.admitted_from.resolve() if a.admitted_from else out
    if out==HERE or HERE in out.parents:
        p.error('choose an output directory outside the published packet')
    bench=first.pinned_harness(out)
    ARMS=RESIDUAL if a.family=='residual' else MAINTAINED
    CASES=tuple((*c,0) for c in bench.CASES)+tuple(('rgba',(1280,720),dr,pad) for pad in (16,32) for dr in ('clock','cclock'))
    if a.measure and (out/'samples.tsv').exists():
        p.error('completed or partial raw samples already exist')
    if a.admitted_from and clients==out:
        p.error('choose a fresh output directory separate from the admitted binaries')
    if a.admitted_from or (a.measure and (clients/'admission.json').exists()):
        sources=out/'replay-inputs'
        sources.mkdir(parents=True,exist_ok=True)
        source_inputs(a,sources)
        for arm in ARMS[1:]:
            assert (clients/'prepared'/(arm+'.vive')).read_bytes()==(sources/(arm+'.vive')).read_bytes()
        prior=json.loads((clients/'provenance.json').read_text())
        for arm in ARMS:
            assert prior['links'][arm]['working_directory']==str(a.stock if arm=='stock' else a.candidate)
        for arm in ARMS[1:]:
            assert prior['native'][arm]['export'][0]==str(a.native_c)
            assert str(a.runtime) in prior['native'][arm]['cc']
        admission=qualify(clients)
        assert json.dumps(admission,sort_keys=True)==json.dumps(json.loads((clients/'admission.json').read_text()),sort_keys=True)
        if a.admitted_from:
            out.mkdir(parents=True,exist_ok=True)
            for name in ('admission.json','provenance.json'):
                first.save(out/name,(clients/name).read_bytes())
            first.json_file(out/'executable-source.json',dict(admitted_from=str(clients),rebuilt=False,
                method='Reran all pixel/metadata/pitch checks against the same original executable files.'))
    else:
        first.json_file(out/'provenance.json',prepare(a,out))
        admission=qualify(out)
        first.json_file(out/'admission.json',admission)
    print('Admitted',len(admission['cases']),'pixel/clock/pitch cells across',len(ARMS),'arms,',
          admission['visible_bytes_per_arm'],'visible bytes each.',flush=True)
    if a.measure:
        first.json_file(out/'results.json',measure(out,admission,a.seed,clients))


if __name__=='__main__':
    main()
