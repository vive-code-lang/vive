"""Compare the actual authored bodies at two revisions using the same compiler and host ABI."""
import argparse
import collections
import concurrent.futures
import ctypes
import json
import platform
import random
import re
import statistics
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.compiler_exports.mixed_packages import instructions

BASE = '2d03dfdce'
WORD = ctypes.c_uint64
MAX = (1 << 64) - 1
PROC = re.compile(r'^((?:(?:private|policy) )?proc (\w+) in [^\n]+)\n(.*?)^end$', re.M | re.S)
CONSTANTS = re.compile(r'(?<![\w.])(?:0x[0-9a-f]+|[0-9]+)(?![\w.])')
INPUTS = [0,1,2,3,4,7,8,12,15,16,23,24,31,32,40,63,64,127,128,255,256,4095,65535,
          (1<<31)-1,(1<<32)-1,1<<32,(1<<63)-1,1<<63,MAX-1,MAX]


def git(*args):
    return subprocess.check_output(['git','-C',ROOT,*args],text=True)


def candidates(base, paths):
    rows=[]
    for path in paths:
        text=(ROOT/path).read_text()
        if 'surface {' not in text:
            continue
        old=git('show',f'{base}:{path}')
        originals={m[2]:m for m in PROC.finditer(old)}
        for m in PROC.finditer(text):
            if not m[3].startswith('surface {\n'):
                continue
            name=m[2]
            original=originals[name]
            if original[1]!=m[1]:
                raise ValueError(f'{path}: changed frame for {name}')
            def public(fragment):
                return fragment.removeprefix('private ')
            arity=sum(x.endswith(':word') and '?' not in x
                      for x in m[1].split(' in ',1)[1].split(' ok ',1)[0].split())
            rows.append(dict(path=path,name=name,arity=arity,core=public(original[0]),surface=public(m[0]),
                             frame=m[1],core_body=original[3],surface_body=m[3]))
    return rows


def build(rows, area, host, compiler):
    for arm in ('core','surface'):
        file=area/(arm+'.vive')
        file.write_text('\n'.join(r[arm] for r in rows)+'\n')
        out=area/arm
        flags=[arg for i,r in enumerate(rows) for arg in (r['name'],f'vive_case_{i}')]
        subprocess.run([compiler,'export-many',file,out,*flags],check=True,stdout=subprocess.DEVNULL)
    def compile_one(key):
        arm,i=key
        generated=area/arm/f'vive_case_{i}.c'
        obj=generated.with_suffix('.o')
        subprocess.run([host,'-std=c11','-O3','-fPIC','-I',ROOT/'core/runtime','-c',generated,'-o',obj],check=True)
        return key,instructions(obj,obj.with_suffix('.text'))
    with concurrent.futures.ThreadPoolExecutor() as pool:
        obj=dict(pool.map(compile_one,[(arm,i) for arm in ('core','surface') for i in range(len(rows))]))
    for arm in ('core','surface'):
        subprocess.run([host,'-shared',*(area/arm/f'vive_case_{i}.o' for i in range(len(rows))),
                        '-o',area/(arm+'.so')],check=True)
    return obj


def tapes(row):
    count=row['arity']
    rng=random.Random(9231+count)
    constants=sorted({int(n,0) for n in CONSTANTS.findall(row['core_body'])})
    values=sorted(set(INPUTS+[v for c in constants for v in (c-1,c,c+1) if 0<=v<=MAX]))
    records=[()] if not count else [tuple([v]*count) for v in values]
    if count:
        for col in range(count):
            for v in values:
                base=[1]*count
                base[col]=v
                records.append(tuple(base))
        records.extend(tuple(rng.choice(values) for _ in range(count)) for _ in range(1024))
        records.extend(tuple(rng.getrandbits(64) for _ in range(count)) for _ in range(256))
    return records


def compare(rows, area, obj, rounds, calls):
    libs={arm:ctypes.CDLL(str(area/(arm+'.so'))) for arm in ('surface','core')}
    report=[]
    host_runner=area/'measure'
    subprocess.run(['clang','-std=c11','-O3',Path(__file__).with_name('native.c'),'-o',host_runner,
                    *([] if sys.platform=='darwin' else ['-ldl'])],check=True)
    for i,row in enumerate(rows):
        tape=tapes(row)
        fs=[]
        for arm in ('core','surface'):
            fn=getattr(libs[arm],f'vive_case_{i}')
            fn.argtypes=[WORD]*row['arity']+[ctypes.POINTER(WORD)]
            fn.restype=ctypes.c_bool
            fs.append(fn)
        hits=collections.Counter()
        mismatch=None
        for inputs in tape:
            outs=[WORD(0xd6e8feb86659fd93),WORD(0xd6e8feb86659fd93)]
            result=[(f(*inputs,ctypes.byref(out)),out.value) for f,out in zip(fs,outs)]
            if result[0]!=result[1]:
                mismatch=dict(inputs=inputs,core=result[0],surface=result[1]);break
            hits[str(result[0][0])]+=1
        native={}
        for shape in (() if mismatch else ('small','boundary')):
            # The timed tape is fixed for all trials; both arms consume the same ABI and data.
            rng=random.Random(92+i)
            choices=[v for v in INPUTS if v<=64] if shape=='small' else [*INPUTS, *[int(n,0) for n in CONSTANTS.findall(row['core_body'])]]
            words=[rng.choice(choices) for _ in range(256*max(1,row['arity']))]
            file=area/'tape.bin';file.write_bytes(struct.pack('='+str(len(words))+'Q',*words))
            timed=subprocess.run([host_runner,area/'core.so',area/'surface.so',f'vive_case_{i}',
                str(row['arity']),file,str(rounds),str(calls)],text=True,capture_output=True)
            if timed.returncode:
                mismatch=dict(timed_shape=shape,status=timed.returncode,stderr=timed.stderr)
                break
            seq=timed.stdout
            native[shape]=[list(map(float,line.split())) for line in seq.splitlines()]
        a,b=obj['core',i],obj['surface',i]
        report.append(dict(path=row['path'],name=row['name'],arity=row['arity'],text_bytes=[len(a),len(b)],
                           identical=a==b,observations=hits,mismatch=mismatch,runtime=native))
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--base',default=BASE)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--rounds',type=int,default=15)
    p.add_argument('--calls',type=int,default=250000)
    p.add_argument('--paths',nargs='*')
    p.add_argument('--compiler',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    a=p.parse_args()
    paths=a.paths or git('ls-files','core/std/*.vive','ports/**/*.vive').splitlines()
    rows=candidates(a.base,paths)
    a.work.mkdir(parents=True,exist_ok=True)
    obj=build(rows,a.work,'clang',a.compiler)
    report=compare(rows,a.work,obj,a.rounds,a.calls)
    info=dict(revision=git('rev-parse','HEAD').strip(),base=git('rev-parse',a.base).strip(),
              clang=subprocess.check_output(['clang','--version'],text=True).splitlines()[0],
              cpu=subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip() if sys.platform=='darwin'
                else next(l.split(':',1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')),
              calls=a.calls,rounds=a.rounds,cases=report)
    a.output.write_text(json.dumps(info,indent=2)+'\n')
    for r in report:
        print(r['name'],'mismatch' if r['mismatch'] else 'identical' if r['identical'] else 'different',
              r['text_bytes'],[(k,round(statistics.median(b/a for a,b in trials),3)) for k,trials in r['runtime'].items()])


if __name__=='__main__':
    main()
