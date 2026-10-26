"""Time full, uninstrumented SDL dummy playback commands after media admission."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import STOCK_REV, SDL_REV, shim_env


def child_time():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for flag in ('stock','vive','sdl-prefix','fixtures','qualification','report'):
        ap.add_argument('--'+flag,required=True,type=Path)
    ap.add_argument('--pairs',type=int,default=4);args=ap.parse_args()
    if args.pairs<2 or args.pairs%2:ap.error('--pairs must be even')
    gate=json.loads(args.qualification.read_text());audio={row['name']:row for row in gate['audio']}
    assert 'inclusive-packet-file' in audio and 'pcm16-8000-1-file' in audio
    assert any(row['name']=='rational-rate' and row['exact_display_RGBA_bytes'] for row in gate['video'])
    fixtures=[('128ms-WAVE','inclusive-packet-file.wav',8000,1024,['-nodisp','-t','64ms','-f','wav']),
              ('512ms-WAVE','pcm16-8000-1-file.wav',8000,4096,['-nodisp','-f','wav']),
              ('eight-Y4M-pictures','rational-rate.y4m',30000/1001,8,['-an','-f','yuv4mpegpipe'])]
    cpu=(subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip()
         if platform.system()=='Darwin' else platform.processor())
    report=dict(host=dict(system=platform.system(),release=platform.release(),machine=platform.machine(),CPU=cpu),
                stock_revision=STOCK_REV,SDL_revision=SDL_REV,SDL_driver='dummy',SDL_renderer='software',
                qualifier='unmodified ffplay and standalone release, no callback or readback interposition',
                timer='parent monotonic_ns immediately before exec to process exit; child user+system CPU from wait',
                pairs=args.pairs,seed=1568,rows=[],cohorts=[])
    env=shim_env(args.sdl_prefix.resolve());arms={'stock':args.stock.resolve(),'vive':args.vive.resolve()}
    for key in ('DYLD_INSERT_LIBRARIES','LD_PRELOAD','VIVE_PLAY_CAPTURE','VIVE_PLAY_EVENTS','VIVE_PLAY_READBACK'):
        env.pop(key,None)
    rand=random.Random(report['seed'])
    for name,filename,rate,count,options in fixtures:
        path=args.fixtures.resolve()/filename
        opts=['-hide_banner','-autoexit','-nostats','-v','error',*options]
        order=['stock-first']*(args.pairs//2)+['vive-first']*(args.pairs//2);rand.shuffle(order)
        observed={arm:[] for arm in arms}
        for block in range(-1,args.pairs):
            pair=['stock','vive'] if block==-1 or order[block]=='stock-first' else ['vive','stock']
            for slot,arm in enumerate(pair):
                started_at=datetime.now(timezone.utc).isoformat();cpu0=child_time();start=time.monotonic_ns()
                p=subprocess.run([arms[arm],*opts,path],stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,
                                 env=env,timeout=5);wall=time.monotonic_ns()-start;cpu_ms=(child_time()-cpu0)*1000
                assert p.returncode==0,(arm,name,p.stderr[-300:]);wall_ms=wall/1e6
                report['rows'].append(dict(case=name,block=block,warmup=block<0,position=slot+1,arm=arm,
                                           started_at=started_at,ended_at=datetime.now(timezone.utc).isoformat(),
                                           wall_ms=round(wall_ms,3),child_cpu_ms=round(cpu_ms,3),status=p.returncode))
                if block>=0:observed[arm].append(wall_ms)
        report['cohorts'].append(dict(name=name,path=filename,fixture_bytes=path.stat().st_size,
                                      selected_units=count,unit_rate_Hz=rate,source_nominal_ms=count/rate*1000,
                                      command=['<ffplay>',*opts,'<fixture>'],
                                      median_wall_ms={k:round(statistics.median(t),3) for k,t in observed.items()}))
    args.report.write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
