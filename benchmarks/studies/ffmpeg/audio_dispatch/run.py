"""Measure the registered AVFilter, selected FIR callback, or complete AMV audio processes."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import platform
import re
import resource
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from prepare import MEDIA, ROOT
sys.path.insert(0,str(ROOT/'ports/ffmpeg'))
from fixtures import bench_input

ARMS = ('stock','before','after')

def order(round_id):
    return ARMS[round_id%3:]+ARMS[:round_id%3]

def invoke(argv, cwd=None):
    start_cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
    start=time.monotonic_ns()
    child=subprocess.run([str(x) for x in argv],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    elapsed=time.monotonic_ns()-start
    end_cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
    if child.returncode:
        raise RuntimeError(f'{argv[0]} exited {child.returncode}\n{child.stderr.decode(errors="replace")}')
    clocks={'wall_ns':elapsed,'child_user_ns':round((end_cpu.ru_utime-start_cpu.ru_utime)*1e9),
            'child_system_ns':round((end_cpu.ru_stime-start_cpu.ru_stime)*1e9)}
    return child.stdout,clocks

def volume(products, work, rounds, cycles):
    rows=[]
    events=[]
    for size in [160,4096]:
        count=4*size*2
        data=bench_input('s16le',count)
        pcm=work/f'volume-{size}.s16le'
        pcm.write_bytes(data)
        signed=struct.unpack(f'<{count}h',data)
        expected=struct.pack(f'<{count}h',*(max(-32768,min(32767,(v*384+128)>>8)) for v in signed))
        for fmt in ['s16','s16p']:
            for shared in [0,1]:
                for arm in ['before','after']:
                    dest=work/f'observed-{arm}.pcm'
                    observed=subprocess.run([str(products/arm/'volume-observed'),fmt,'2',str(size),'384',
                                             str(shared),'1',str(pcm),str(dest)],capture_output=True,check=True)
                    match=re.search(rb'^VIVE_VOLUME (\d+) (\d+) (\d+)$',observed.stderr,re.M)
                    calls,accepted,refused=map(int,match.groups()) if match else (-1,-1,-1)
                    # The client sends one complete warm corpus and one observed cycle.
                    if calls!=8*(2 if fmt=='s16p' else 1) or accepted!=2*len(expected) or refused or dest.read_bytes()!=expected:
                        raise ValueError(f'{arm} {fmt} did not process the full registered plane history')
                    events.append(dict(arm=arm,format=fmt,shared=bool(shared),packet_samples=size,
                                       graph_frames=8,checked_volume_calls=calls,accepted_bytes=accepted,refused=refused))
                for trial in range(rounds):
                    for arm in order(trial):
                        dst=work/f'volume-{arm}.pcm'
                        result,_=invoke([products/arm/'volume-api',fmt,2,size,384,shared,cycles,pcm,dst])
                        ns,frames,samples=map(int,result.split())
                        if (dst.read_bytes()!=expected or frames!=4*cycles or samples!=count*cycles):
                            raise ValueError(f'{arm} changed {fmt} frame content or sample count')
                        rows.append(dict(arm=arm,trial=trial,format=fmt,shared=bool(shared),packet_samples=size,
                                         frames=frames,samples=samples,checked_pcm_bytes=len(expected),resident_ns=ns))
    return {'timings':rows,'registered_events':events}

def symbols(exe):
    result={}
    for line in subprocess.check_output(['nm','-an',exe],text=True).splitlines():
        match=re.match(r'^([0-9a-fA-F]+)\s+[Tt]\s+(.*)$',line)
        if match: result[int(match[1],16)]=match[2]
    return result

def fir(products, rounds, reps):
    exes={'stock':products/'before/fir-dispatch','before':products/'before/fir-dispatch','after':products/'after/fir-dispatch'}
    names={exe:symbols(exe) for exe in set(exes.values())}
    rows=[]
    for profile,id_ in [('forced-scalar',5),('detected-fma3',7)]:
        for trial in range(rounds):
            for arm in order(trial):
                exe=exes[arm]
                result,_=invoke([exe,id_,int(arm!='stock'),reps])
                ns,cpu,address,size,used,index,fraction=result.split()
                callback=names[exe][int(address,16)]
                expected='resample_linear_float' if id_==5 else 'ff_resample_linear_float_fma3'
                if callback!=expected or int(size)!=512:
                    raise ValueError(f'{profile} selected {callback} for {size!r} output bytes')
                rows.append(dict(arm=arm,trial=trial,profile=profile,callback=callback,cpu_flags=int(cpu),
                                 calls=reps,taps=32,output_samples=128,checked_pcm_bytes=int(size),
                                 consumed=int(used),next_phase=int(index),next_fraction=int(fraction),callback_ns=int(ns)))
    return rows

def guest_counts(path):
    names={};counts={};events=[];total=None;callee=''
    for line in path.read_text().splitlines():
        if line.startswith('events:'): events=line.split()[1:]
        elif line.startswith('summary:'): total=list(map(int,line.split()[1:]))
        elif line.startswith(('fn=','cfn=')):
            match=re.match(r'(c?)fn=(?:\((\d+)\) ?)?(.*)',line)
            call,number,label=match.groups()
            if number and label: names[number]=label
            if call: callee=label or names.get(number,'')
        elif line.startswith('calls='):
            for function in ['vive_swr_fir_float','vive_swr_float_fma3','vive_swr_float_portable','ff_resample_common_float_fma3']:
                if callee==function: counts[function]=counts.get(function,0)+int(line[6:].split()[0])
    if total is None or 'Ir' not in events or total[events.index('Ir')]<=0:
        raise ValueError(f'No retired guest instruction count in {path}')
    return total[events.index('Ir')],counts

def movie(products, work, media, rounds, full):
    exe={arm:products/arm/'ffmpeg-audio' for arm in ARMS}
    common=['-v','error','-nostdin','-threads','1','-i',media,'-map','0:a:0']
    output=['-c:a','pcm_s16le','-threads','1','-f','s16le','pipe:1']
    rate=['-ac','2','-ar','44100']
    original,_=invoke([exe['stock'],*common,*output])
    if len(original)!=1587616: raise ValueError('The original movie must decode to 793,808 mono samples')
    fixed=work/'stock-identity.pcm'
    fixed.write_bytes(original if full else original[:2*16384])
    limit=[] if full else ['-frames:a','8']
    jobs={'movie-identity':[*common,*limit,*output],
          'movie-resample':[*common,*limit,*rate,*output],
          'fixed-pcm-resample':['-v','error','-nostdin','-f','s16le','-ar','22050','-ac','1','-threads','1',
                                 '-i',fixed,'-map','0:a:0',*rate,*output]}
    gold={name:invoke([exe['stock'],*args])[0] for name,args in jobs.items()}
    if full and (gold['movie-identity']!=original or gold['movie-resample']!=gold['fixed-pcm-resample']
                 or len(gold['movie-resample'])!=6350464):
        raise ValueError('Full movie and fixed-PCM commands must agree on every one of the 6,350,464 output bytes')
    results=[]
    for name,args in jobs.items():
        observations=[]
        for trial in range(rounds):
            for arm in order(trial):
                pcm,clocks=invoke([exe[arm],*args])
                if pcm!=gold[name]:raise ValueError(f'{arm} changed {name} PCM')
                observations.append(dict(arm=arm,trial=trial,**clocks))
        counters=[]
        for arm in ARMS:
            profile=work/f'{name}-{arm}.callgrind'
            pcm,_=invoke(['valgrind','--tool=callgrind','--cache-sim=no','--branch-sim=no',
                          '--callgrind-out-file='+str(profile),exe[arm],*args])
            if pcm!=gold[name]:raise ValueError(f'Instrumented {arm} changed {name} PCM')
            ir,calls=guest_counts(profile)
            if arm!='stock' and name!='movie-identity' and not calls.get('vive_swr_fir_float'):
                raise ValueError(f'{arm} {name} did not call the registered checked FIR')
            counters.append(dict(arm=arm,guest_instructions=ir,observed_calls=calls))
        arguments=[('$MOVIE' if x==media else '$STOCK_PCM' if x==fixed else x) for x in args]
        results.append(dict(job=name,argv=arguments,pcm_bytes=len(gold[name]),native_trials=observations,callgrind=counters))
    return results

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case',choices=['volume','fir','movie'])
    parser.add_argument('--products',type=Path,default=Path(os.environ.get('VIVE_FFMPEG_AUDIO_PRODUCTS',ROOT/'.research-cache/ffmpeg/audio-dispatch')))
    parser.add_argument('--media',type=Path,help='original FFmpeg amv/MTV_high_res_320x240_sample_Penguin_Joke_MTV_from_WMV.amv')
    parser.add_argument('--full',action='store_true',help='run the complete original movie and complete fixed PCM')
    parser.add_argument('--rounds',type=int,default=3)
    parser.add_argument('--cycles',type=int,default=4,help='AVFilter cycles over four prepared frames')
    parser.add_argument('--reps',type=int,default=128,help='selected FIR calls per timed observation')
    parser.add_argument('--cpu',type=int,help='pin this receiver and its children to one Linux CPU')
    parser.add_argument('--artifacts',type=Path,help='retain outputs, Callgrind files and report in a new directory')
    args=parser.parse_args()
    if min(args.rounds,args.cycles,args.reps)<1: parser.error('rounds, cycles and reps must be positive')
    if args.cpu is not None: os.sched_setaffinity(0,{args.cpu})
    products=args.products.resolve()
    if args.artifacts:
        work=args.artifacts.resolve();work.mkdir(parents=True,exist_ok=False)
        context=nullcontext(str(work))
    else:
        context=tempfile.TemporaryDirectory(prefix='vive-audio-dispatch-')
    with context as directory:
        work=Path(directory)
        if args.case=='volume':
            measurements=volume(products,work,args.rounds,args.cycles)
        elif args.case=='fir':
            measurements=fir(products,args.rounds,args.reps)
        else:
            media=(args.media or products/'fixtures'/MEDIA).resolve()
            measurements=movie(products,work,media,args.rounds,args.full)
        receipt=json.loads((products/'products.json').read_text())
        cpuinfo=next(line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name'))
        report={'case':args.case,'host':platform.machine(),'cpu_model':cpuinfo,'cpu_affinity':sorted(os.sched_getaffinity(0)),
                'rounds':args.rounds,'products':receipt,'measurements':measurements}
        if args.case=='movie':
            report.update(input=MEDIA,complete_movie=args.full,valgrind=subprocess.check_output(['valgrind','--version'],text=True).strip())
        result=json.dumps(report,indent=2)+'\n'
        if args.artifacts: (work/'report.json').write_text(result)
        print(result,end='')

if __name__=='__main__':
    main()
