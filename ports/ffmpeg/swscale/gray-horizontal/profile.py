"""Development diagnostic. Time stages inside the pinned generated gray resize."""
import argparse
import ctypes as C
import json
import random
import re
import statistics
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns
swscale=Path(__file__).resolve().parents[1]
repo=swscale.parents[2]
sys.path.insert(0,str(swscale))
from geometry_bench import SIZES,checkout_control
from geometry_check import resize_stock
from check import BYTE,WORD,POINTER
CC=(repo/'.research-cache/ffmpeg/png-samples-fc5d5d53/core/.lake/build/bin/nativeC').resolve()
FF=(repo/'.research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock/ffmpeg').resolve()
REV='3bf5b82988fe535e2b82e7c0fe15fe324634d862'
STAGES=['xplan','yplan','mid_alloc','horizontal','vertical']
intro="""#define _POSIX_C_SOURCE 200809L
#include <time.h>
#include <stdint.h>
static uint64_t ts(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
uint64_t stage[5];
#define MEASURE(slot,expr) (stage[slot]=ts(),(expr) ? (stage[slot]=ts()-stage[slot],1) : 0)
"""


def instrument(code):
    # The wrapper for sws_gray_resize has only these five fallible calls.
    # Choose by its intrinsic allocation and three locally owned filter/plane buffers.
    bodies=re.finditer(r'^static inline bool vv_p_\d+\([^\n]+\) \{\n.*?^\}',code,re.M|re.S)
    body=next(m for m in bodies if len(re.findall(r'^  vv_owner s\d+;',m[0],re.M))==3 and 'vv_owner_new' in m[0])
    original=body[0]
    pat=re.compile(r'if \(((?:vv_p_\d+|vv_owner_new)\([^\n]*?\))\) goto')
    matches=pat.findall(original)
    assert len(matches)==5 and matches[0].split('(')[0]==matches[1].split('(')[0] and matches[2].startswith('vv_owner_new'),matches
    ix=iter(range(5))
    replacement=pat.sub(lambda m:f'if (MEASURE({next(ix)}, {m[1]})) goto',original)
    return intro+code[:body.start()]+replacement+code[body.end():]


def library(work,code,name,cc):
    unit=work/(name+'.c'); unit.write_text(code)
    so=work/(name+'.so')
    subprocess.run(['cc','-std=c11','-O3','-fPIC','-shared','-I',cc.parents[3]/'runtime',unit,'-o',so],check=True)
    lib=C.CDLL(str(so));fn=lib.vive_sws_resize
    fn.argtypes=[POINTER,C.c_size_t,POINTER,C.c_size_t,*[WORD]*8,C.POINTER(WORD)]
    fn.restype=C.c_bool
    return lib,fn


def run():
    p=argparse.ArgumentParser();p.add_argument('--report',type=Path,required=True);p.add_argument('--native-c',type=Path,default=CC);p.add_argument('--stock',type=Path,default=FF);args=p.parse_args()
    cells=[]
    with TemporaryDirectory(prefix='vive-gray-stage-') as tmp:
        work=Path(tmp);sd=checkout_control(work,REV);cc=args.native_c.resolve()
        code=subprocess.check_output([cc,'export',sd/'resize.vive','sws_resize','vive_sws_resize'],text=True)
        plain,baseline=library(work,code,'plain',cc); lib,fn=library(work,instrument(code),'instrumented',cc)
        stages=(WORD*5).in_dll(lib,'stage')
        for sw,sh,dw,dh in SIZES:
            raw=random.Random(3+sw*7919+sh*17+2).randbytes(sw*sh)
            src=(BYTE*len(raw)).from_buffer_copy(raw)
            dst=(BYTE*(dw*dh))(); out=WORD(19); dims=[sw,sh,dw,dh]
            for mode,label in [(1,'bilinear'),(2,'bicubic')]:
                gold=resize_stock(args.stock,raw,2,dims,label)
                callargs=[src,len(src),dst,len(dst),2,mode,*dims,sw,dw,C.byref(out)]
                for f in (baseline,fn):
                    assert f(*callargs) and out.value==len(dst) and bytes(dst)==gold
                records=[]
                for i in range(12):
                    times={}
                    for arm in ('plain','instrumented') if i%2==0 else ('instrumented','plain'):
                        t=perf_counter_ns();assert (fn if arm=='instrumented' else baseline)(*callargs)
                        times[arm]=perf_counter_ns()-t
                    assert bytes(dst)==gold
                    records.append({**times,**dict(zip(STAGES,list(stages)))})
                med={k:statistics.median(row[k] for row in records) for k in records[0]}
                print(dims,label,[(k,round(v/1000,1)) for k,v in med.items()],flush=True)
                cells.append({'geometry':dims,'filter':label,'medians_ns':med,'samples_ns':records})
    args.report.write_text(json.dumps({'control':REV,'compiler':'fc5d5d5307b5efda65744ae73528238c06740a34','cases':cells},indent=2)+'\n')
if __name__=='__main__':run()
