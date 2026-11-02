"""Sample user-mode PCs in unchanged ordinary x86-64 FFmpeg processes on the 720p fixture."""
import argparse
from bisect import bisect_right
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

from build import HERE


def symbols(exe):
    listing=subprocess.check_output(['readelf','-sW',exe],text=True,encoding='utf-8',errors='replace')
    owner=''
    table={}
    for line in listing.splitlines():
        m=re.match(r'\s*\d+:\s+([0-9a-f]+)\s+(\d+)\s+(\w+)\s+(\w+)\s+\w+\s+\S+\s+(.+)',line)
        if not m:continue
        at,n,kind,bind,name=m.groups()
        if kind=='FILE': owner=name
        elif kind=='FUNC' and int(n):
            table[int(at,16)]=(int(n),name,owner if bind=='LOCAL' else '')
    return table


def sample(stock,checked,out,cpu,repeats):
    os.sched_setaffinity(0,{cpu});out.mkdir(parents=True,exist_ok=True)
    lib=out/'pcs.so'
    subprocess.run(['clang','-std=c11','-O2','-shared','-fPIC',HERE/'profile_cpu.c','-ldl','-o',lib],check=True)
    src=HERE/'fixtures/throughput-720p.h264'
    argv=['-nostdin','-hide_banner','-loglevel','error','-xerror','-err_detect','explode','-threads','1','-filter_threads','1',
          '-i',str(src),'-map','0:v:0','-threads','1','-c:v','rawvideo','-f','rawvideo','-y',os.devnull]
    products={'stock':stock,'checked':checked}
    maps={k:symbols(p/'ffmpeg_g') for k,p in products.items()}
    positions={k:sorted(v) for k,v in maps.items()}
    funcs={k:Counter() for k in products};totals={k:Counter() for k in products};children=[]
    for i in range(repeats):
        for arm in (('stock','checked') if i%2==0 else ('checked','stock')):
            path=out/f'{arm}-{i:02d}.pcs'
            env={**os.environ,'LD_PRELOAD':str(lib),'VIVE_CABAC_PC_SAMPLES':str(path)}
            proc=subprocess.Popen([products[arm]/'ffmpeg',*argv],stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,env=env)
            mask=sorted(os.sched_getaffinity(proc.pid));_,errors=proc.communicate()
            if proc.returncode or errors or mask!=[cpu]: raise ValueError((arm,proc.returncode,errors,mask))
            children.append(dict(arm=arm,repeat=i,pid=proc.pid,affinity=mask))
            for line in path.read_text().splitlines():
                token,value=line.split();hits=int(value);key='shared libraries'
                if token!='outside':
                    addr=int(token,16);ii=bisect_right(positions[arm],addr)-1
                    if ii>=0:
                        loc=positions[arm][ii];extent,name,file=maps[arm][loc]
                        key=(file+'::' if file else '')+name if addr<loc+extent else '<alignment or assembler label>'
                    else:key='<unknown main text>'
                funcs[arm][key]+=hits
                if 'h264_cabac_residual.c::' in key or 'vive_h264_cabac_residual' in key:
                    group='Vive residual blocks'
                elif 'h264_cabac_syntax.c::' in key or 'vive_h264_cabac_syntax' in key:
                    group='Vive syntax calls'
                elif 'h264_cabac.c::' in key or 'ff_h264_decode_mb_cabac' in key:
                    group='native CABAC object'
                elif 'vive_h264' in key or re.match(r'h264_(cabac_|direct_|ref_|dpb_|mmco_).*\.c::vv_',key):
                    group='other Vive H264'
                else:group='remaining process'
                totals[arm][group]+=hits
    result=dict(source='63b648c8df8648dd9fff2f022a440d62accb7741',cpu=cpu,interval_us=1000,
                address_bin_bytes=16,repeats_per_arm=repeats,argv=argv,programs={k:str(p/'ffmpeg') for k,p in products.items()},
                symbols={k:str(p/'ffmpeg_g') for k,p in products.items()},children=children,
                groups={k:dict(v.most_common()) for k,v in totals.items()},
                functions={k:dict(v.most_common()) for k,v in funcs.items()})
    (out/'run.json').write_text(json.dumps(result,indent=2)+'\n')
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('stock','checked','out'):p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--cpu',type=int,required=True);p.add_argument('--repeats',type=int,default=24)
    a=p.parse_args();r=sample(a.stock.resolve(),a.checked.resolve(),a.out.resolve(),a.cpu,a.repeats)
    for arm,v in r['groups'].items(): print(arm,v)
