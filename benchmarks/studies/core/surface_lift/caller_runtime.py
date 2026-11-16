"""Exercise changed public callers through their real C signatures and surrounding code."""
import argparse
import ctypes
import json
import random
import re
import statistics
import struct
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.core.surface_lift.qualify import INPUTS, MAX

DOCS=[b'0',b'12345678',b'-17.25e+03',b'{"items":[0,true,false,null]}',b'1e',b'0.0.0',b'[1,2,3]',
      b'{"number":999,"label":"x"}',b'-0.01',b'[1,{"x":2},3]',b'[]',b'{"a":1,}',b'']
PREAMBLE = '''#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <dlfcn.h>
typedef uint64_t word;
typedef struct { word scalar[24]; unsigned char data[8][256]; } sample;
static sample tape[256];
static unsigned char scratch[2][8][512];
static unsigned long long now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return (unsigned long long)t.tv_sec*1000000000+t.tv_nsec; }
'''


def generate(path, formals):
    inputs=[(a.split(':')[0],a.split(':')[1]) for a in formals if a!='val' and '?' not in a]
    results=[a for a in formals if '?' in a]
    types=[];args=[];views=[]
    for i,(name,kind) in enumerate(inputs):
        if kind=='word':
            types.append('word');args.append(f'v->scalar[{i}]')
        else:
            b=len(views);views.append((name,kind));types.extend(['const unsigned char *' if kind=='bytes' else 'unsigned char *','size_t'])
            args.extend([f'v->data[{b}]' if kind=='bytes' else f'scratch[arm][{b}]',f'v->scalar[{i}]'])
    types+=['word *']*len(results);args+=[f'&out[{i}]' for i in range(len(results))]
    code=PREAMBLE+'typedef bool (*callee)('+','.join(types)+');\n'
    code+='''static unsigned long long visit(callee f, int arm, int calls, int observe, unsigned *success) {
    word sum=0;
    for(int i=0;i<calls;++i) {
        const sample *v=&tape[i&255];
        word out[NOUT]={0};
        bool ok=f(ARGS);
        sum+=ok; *success+=(unsigned)ok;
        for (int j=0;j<NOUT;++j) sum+=out[j]^(sum<<3);
        if(observe) { OBSERVE }
    }
    return sum;
}
int main(int argc,char **argv){
    if (argc!=6) return 2;
    FILE *fp=fopen(argv[3],"rb"); if (!fp || fread(tape,sizeof tape,1,fp)!=1) return 2; fclose(fp);
    callee f[2]; for (int k=0;k<2;++k) {void *lib=dlopen(argv[k+1],RTLD_NOW|RTLD_LOCAL); if(!lib || !(f[k]=(callee)dlsym(lib,"vive_caller"))) return 3;}
    unsigned good[2]={0,0};
    if(visit(f[0],0,256,1,&good[0])!=visit(f[1],1,256,1,&good[1]) || good[0]!=good[1]) return 4;
    printf("cases %u %u\\n",good[0],256-good[0]);
    int trials=atoi(argv[4]), calls=atoi(argv[5]); double ns[2]; word sums[2];
    for(int r=0;r<=trials;r++){
        int first=(r^(r>>1))&1;
        for(int j=0;j<2;j++){
            int arm=first^j; memset(scratch[arm],0,sizeof scratch[arm]);
            unsigned ignored=0; unsigned long long start=now();
            sums[arm]=visit(f[arm],arm,calls,0,&ignored); ns[arm]=(double)(now()-start)/calls;
        }
        if(sums[0]!=sums[1]) return 5;
        if(r) printf("%.6f %.6f\\n",ns[0],ns[1]);
    }
}'''.replace('NOUT',str(len(results))).replace('ARGS',','.join(args)).replace('OBSERVE',' '.join(
        f'for(int j=0;j<512;j++) sum=(sum^scratch[arm][{i}][j])*1099511628211ull;' for i,(_,k) in enumerate(views) if k=='mutbytes'))
    path.write_text(code)
    return inputs


def packed_sample(scalars, buffers):
    words = struct.pack('=24Q', *scalars, *([0] * (24 - len(scalars))))
    views = [data.ljust(256, b'\0') for data in buffers]
    return words + b''.join(views) + bytes(256 * (8 - len(views)))


def packed_images(name, shape, rng):
    # Valid strides and extents let the port reach its row-size, conversion and
    # resize decisions. The boundary tape shortens alternate destinations by a byte.
    def layout(fmt, width, height, padding):
        row = (width + 7) // 8 if fmt < 2 else width * (1,2,3,6,4,2,4)[fmt - 2]
        stride = row + padding
        return stride, stride * (height - 1) + row

    for i in range(256):
        w, h = 1 + i % 13, 1 + i % 3
        if name == 'sws_image_lanes':
            src, dst = (6, i % 9) if (i // 9) % 2 else (i % 9, 6)
            ss, source = layout(src, w, h, i % 3)
            ds, target = layout(dst, w, h, i % 3)
            args = [src,dst,w,h,ss,ds,(1,4)[i % 2]]
        else:
            fmt = i % 9
            dw, dh = (w,h) if i % 4 == 0 else (1 + (i * 7) % 13,1 + (i // 5) % 3)
            ss, source = layout(fmt, w, h, i % 3)
            ds, target = layout(fmt, dw, dh, i % 2)
            args = [fmt,0,w,h,dw,dh,ss,ds]
        if shape == 'boundary' and i % 2:
            target -= 1
        yield packed_sample([source,target,*args], [rng.randbytes(source)])


def payloads(name, inputs, shape):
    rng=random.Random(319)
    if name in ('sws_image_lanes','sws_resize'):
        yield from packed_images(name, shape, rng)
        return
    for i in range(256):
        scalars=[];buffers=[]
        for k,(param,ty) in enumerate(inputs):
            if ty=='mutbytes':
                buffers.append(b'')
                scalars.append(512)
            elif ty=='bytes':
                if name.startswith(('json','natural_json','span_number')) and param not in ('layout',):
                    data=DOCS[i%len(DOCS)] if shape=='representative' else rng.randbytes(rng.randrange(48))
                elif name=='ascii_signed':
                    data=([b'0',b'-17',b'+22',b'ff01',b'122abc',b'-80000000',b'18446744073709551617'][i%7]
                          if shape=='representative' else rng.randbytes(rng.randrange(32)))
                else:
                    data=rng.randbytes(rng.choice([1,4,8,12,31,64,128,256]) if shape=='representative' else rng.randrange(20))
                buffers.append(data);scalars.append(len(data))
            elif shape=='boundary':
                scalars.append(rng.choice(INPUTS))
            elif param in ('first','at','start','batch_root','channel','diagnostic'):
                scalars.append(0)
            elif param=='radix':
                scalars.append([10,16,8,2][i%4])
            elif param.startswith(('den','td','fd','id','od')) or param in ('channels','cell','bits','w','limit','stop'):
                scalars.append(rng.choice([1,2,4,8,16,32,64]))
            else:
                scalars.append(rng.choice([0,1,2,7,13,25,64,999,1771,(1<<63)-1,MAX]))
        yield packed_sample(scalars, buffers)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',required=True,type=Path)
    p.add_argument('--callers',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--rounds',type=int,default=41)
    p.add_argument('--calls',type=int,default=90000)
    a=p.parse_args()
    caller_rows=json.loads(a.callers.read_text())['callers'];results=[]
    for i,r in enumerate(caller_rows):
        if r.get('identical') is not False:
            continue
        name=r['name'];src=(ROOT/r['path']).read_text()
        forms=re.search(r'^proc '+re.escape(name)+r' in (.*?) ok ',src,re.M)[1].split()
        runner=a.work/f'caller-{i}';code=runner.with_suffix('.c')
        inputs=generate(code,forms)
        subprocess.run(['clang','-std=c11','-O3',code,'-o',runner,*([] if sys.platform=='darwin' else ['-ldl'])],check=True)
        libs=[]
        for arm in ('core','surface'):
            obj=a.work/f'{i}-{arm}.o';lib=obj.with_suffix('.so')
            subprocess.run(['clang','-shared',obj,'-o',lib],check=True);libs.append(lib)
        rt={};obs={}
        for shape in ('representative','boundary'):
            tape=a.work/'caller-tape.bin';tape.write_bytes(b''.join(payloads(name,inputs,shape)))
            result=subprocess.run([runner,*libs,tape,str(a.rounds),str(a.calls)],capture_output=True,text=True)
            if result.returncode:raise ValueError(f'{name} {shape}: caller observation failed with {result.returncode}: {result.stderr}')
            lines=result.stdout.splitlines();obs[shape]=list(map(int,lines[0].split()[1:]))
            rt[shape]=[list(map(float,line.split())) for line in lines[1:]]
        results.append(dict(name=name,path=r['path'],runtime=rt,observations=obs))
        print(name,obs,{k:round(statistics.median(b/a for a,b in v),3) for k,v in rt.items()},flush=True)
        a.output.write_text(json.dumps(dict(cases=results,rounds=a.rounds,calls=a.calls),indent=2)+'\n')


if __name__=='__main__':
    main()
