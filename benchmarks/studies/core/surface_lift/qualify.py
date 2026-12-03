"""Compare the actual authored bodies at two revisions using the same compiler and host ABI."""
import argparse
import collections
import concurrent.futures
import ctypes
import itertools
import json
import os
import random
import re
import statistics
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.inputs import tracked_paths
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


def production_sources(authored=None):
    if authored:
        paths = git('ls-tree', '-r', '--name-only', authored, '--', 'core/std', 'ports').splitlines()
        return sorted(path for path in paths if path.endswith('.vive'))
    paths = git('ls-files', 'core/std/*.vive').splitlines()
    return sorted([*paths, *tracked_paths(('defradb', 'ffmpeg'), '*.vive')])


def candidates(base, paths):
    rows=[]
    for path in paths:
        text=(ROOT/path).read_text()
        if '\nsurface -> ' not in text and '\nsurface {' not in text:
            continue
        old=git('show',f'{base}:{path}')
        originals={m[2]:m for m in PROC.finditer(old)}
        for m in PROC.finditer(text):
            if not m[3].startswith(('surface {','surface -> ')):
                continue
            name=m[2]
            original=originals[name]
            if original[1]!=m[1]:
                raise ValueError(f'{path}: changed frame for {name}')
            args=[x for x in m[1].split(' in ',1)[1].split(' ok ',1)[0].split() if x != 'val' and '?' not in x]
            borrowed=bool(args and args[0].endswith(':bytes'))
            arity=sum(x.endswith(':word') for x in args)
            if arity + borrowed != len(args):
                raise ValueError(f'unhandled native signature: {m[1]}')
            dependency_calls=set(re.findall(r'\bcall\s+(\w+)',original[3]))
            if dependency_calls:
                formals=[a.partition(':')[0] for a in args]
                slots=' '.join(args)
                observe=(f'proc observe_{len(rows)} in {slots} witness?:word ok = witness err =\n'
                         '  locals value:word\n  set value 0\n  drop value\n'
                         +f'  call {name} {" ".join(formals)} value -> ok err\n'
                         +'ok: set witness value\n  return ok\nerr: set witness 0\n  return ok\nend')
                rows.append(dict(path=path,name=name,arity=arity,borrowed=borrowed,destination=None,
                                 core=original[0],surface=m[0],callee_file=True,observer=observe,
                                 frame=m[1],core_body=original[3],surface_body=m[3]))
                continue
            # A real Core caller observes retained argument writes on both exits.
            # The external C scalar ABI alone only exposes fresh results.
            marker = m[3].splitlines()[0].split()
            destination = marker[2] if marker[1]=='->' else None
            def observed(fragment):
                tag = 'candidate_' + str(len(rows))
                definition = re.sub(r'^(?:private )?proc \w+', 'private proc '+tag, fragment, count=1)
                formals = [x.partition(':')[0] for x in args]
                parameters = ' '.join('val '+x if x.endswith(':word') else x for x in args)
                fresh = '' if destination else ' fresh:word'
                initialize = '' if destination else '  set fresh 0\n  drop fresh\n'
                result = destination or 'fresh'
                actuals = ' '.join([*formals, *([] if destination else ['fresh'])])
                def witness(edge):
                    out = [f'{edge}: set observed {1 if edge=="ok" else 0}']
                    received = [w.partition(':')[0] for w in args if w.endswith(':word')]
                    if not destination and edge=='ok':
                        received.append(result)
                    for x in received:
                        out.extend(['  mul observed observed 0x9e3779b185ebca87',f'  xor observed observed {x}'])
                    out.append('  return ok')
                    return '\n'.join(out)
                def caller(label, edges):
                    return (f'proc {label}_{len(rows)} in {parameters} observed?:word ok = observed err =\n'
                            + (f'  locals{fresh}\n{initialize}' if fresh else '')
                            + f'  call {tag} {actuals} -> ok err\n'+edges+'\nend')
                traced = caller('observe',witness('ok')+'\n'+witness('err'))
                if destination:
                    direct = caller('direct',f'ok: set observed {result}\n  return ok\nerr: return err')
                    return '\n'.join([definition,direct,traced])
                return fragment.removeprefix('private ')+'\n'+traced.replace('call '+tag+' ', 'call '+name+' ')
            rows.append(dict(path=path,name=name,arity=arity,borrowed=borrowed,destination=destination,
                             core=observed(original[0]),surface=observed(m[0]),
                             frame=m[1],core_body=original[3],surface_body=m[3]))
    return rows


def build(rows, area, host, compiler, *, arms=('core','surface')):
    for arm in arms:
        file=area/(arm+'.vive')
        file.write_text('\n'.join(r[arm] for r in rows if not r.get('callee_file'))+'\n')
        out=area/arm
        flags=[arg for i,r in enumerate(rows) if not r.get('callee_file') for arg in
               (f'direct_{i}' if r['destination'] else r['name'],f'vive_case_{i}',f'observe_{i}',f'vive_witness_{i}')]
        if flags:
            subprocess.run([compiler,'export-many',file,out,*flags],check=True,stdout=subprocess.DEVNULL)
        peers=collections.defaultdict(list)
        for i,r in enumerate(rows):
            if r.get('callee_file'):
                peers[r['path']].append((i,r))
        if peers and arm=='core':
            from benchmarks.studies.core.surface_lift.consumers import baseline
            baseline(rows[0]['base'],area/'originals')
        for j,(path,group) in enumerate(peers.items()):
            peer=(ROOT if arm=='surface' else area/'originals')/path
            wrapper=area/f'{arm}-module-{j}.vive'
            wrapper.write_text('import '+os.path.relpath(peer,area)+'\n'+'\n'.join(r['observer'] for i,r in group)+'\n')
            flags=[arg for i,r in group for arg in (r['name'],f'vive_case_{i}',f'observe_{i}',f'vive_witness_{i}')]
            subprocess.run([compiler,'export-many',wrapper,out,*flags],check=True,stdout=subprocess.DEVNULL)
    def compile_one(key):
        arm,i=key
        generated=area/arm/f'vive_case_{i}.c'
        obj=generated.with_suffix('.o')
        subprocess.run([host,'-std=c11','-O3','-fPIC','-I',ROOT/'core/runtime','-c',generated,'-o',obj],check=True)
        witness=generated.with_name(f'vive_witness_{i}.c')
        subprocess.run([host,'-std=c11','-O3','-fPIC','-I',ROOT/'core/runtime','-c',witness,'-o',witness.with_suffix('.o')],check=True)
        return key,instructions(obj,obj.with_suffix('.text'))
    with concurrent.futures.ThreadPoolExecutor() as pool:
        obj=dict(pool.map(compile_one,[(arm,i) for arm in arms for i in range(len(rows))]))
    for arm in arms:
        subprocess.run([host,'-shared',*(area/arm/f'vive_case_{i}.o' for i in range(len(rows))),
                        *(area/arm/f'vive_witness_{i}.o' for i in range(len(rows))),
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
        if count==4:
            records.extend(itertools.product((0,1,MAX),repeat=4))
        records.extend(tuple(rng.getrandbits(64) for _ in range(count)) for _ in range(256))
    return records


# Each buffer is used as an actual byte view. Include valid container headers, short
# descriptors, whitespace, digits and high bytes as well as random payloads.
def byte_inputs():
    from struct import pack
    headers = [b'\x89PNG\r\n\x1a\n', b'RIFF'+pack('<I',8)+b'WEBP'+bytes(4),
               b'PG ML ', b'#?RADIANCE\n', b'/* XPM */', b'DKIF'+pack('<HH',0,32),
               b'DDS '+pack('<III',124,2,7), b'BMP', b'II*\0', b'MM\0*',
               bytes.fromhex('0000000c6a502020'),bytes.fromhex('ff4fff51'), bytes.fromhex('3412'),
               bytes.fromhex('010000000400000044564343'),bytes.fromhex('1ef10d900300000004000000'),
               bytes.fromhex('a2805140'),b'wvpk'+pack('<I',49),b'ds64'+pack('<I',24),b'\xf6',
               b'BM'+bytes(12)+pack('<I',40), b' \r\t\n 12345678', b'01234 ',bytes(range(128))]
    rng=random.Random(38171)
    values=[x[:n] for x in headers for n in sorted({0,1,len(x)//2,len(x)-1,len(x)})]
    values += [bytes([value])*length for length in (2,3,4,8,15,16,32,64,255,256) for value in (0,32,48,127,128,255)]
    values += [rng.randbytes(n) for n in (3,7,16,32,64,255,256)]
    return values


def compare(rows, area, obj, rounds, calls):
    libs={arm:ctypes.CDLL(str(area/(arm+'.so'))) for arm in ('surface','core')}
    report=[]
    host_runner=area/'measure'
    subprocess.run(['clang','-std=c11','-O3',Path(__file__).with_name('native.c'),'-o',host_runner,
                    *([] if sys.platform=='darwin' else ['-ldl'])],check=True)
    for i,row in enumerate(rows):
        case_id=row.get('symbol_id',i)
        tape=tapes(row)
        buffers=byte_inputs() if row['borrowed'] else []
        if buffers:
            tape=[(buffers[i % len(buffers)],*words) for i,words in enumerate(tape)] + [
                (buf,*([offset]*row['arity'])) for buf in buffers for offset in (0,1,2,3,4,7,len(buf),MAX)]
        fs=[]
        witnesses=[]
        for arm in ('core','surface'):
            fn=getattr(libs[arm],f'vive_case_{case_id}')
            fn.argtypes=([ctypes.c_void_p,ctypes.c_size_t] if buffers else [])+[WORD]*row['arity']+[ctypes.POINTER(WORD)]
            fn.restype=ctypes.c_bool
            fs.append(fn)
            witness=getattr(libs[arm],f'vive_witness_{case_id}')
            witness.argtypes,witness.restype=fn.argtypes,fn.restype
            witnesses.append(witness)
        hits=collections.Counter()
        mismatch=None
        for inputs in tape:
            outs=[WORD(0xd6e8feb86659fd93),WORD(0xd6e8feb86659fd93)]
            args=(inputs[0],len(inputs[0]),*inputs[1:]) if buffers else inputs
            result=[(f(*args,ctypes.byref(out)),out.value) for f,out in zip(fs,outs)]
            if result[0]!=result[1]:
                mismatch=dict(inputs=[v.hex() if isinstance(v,bytes) else v for v in inputs],core=result[0],surface=result[1]);break
            observed=[(f(*args,ctypes.byref(out)),out.value) for f,out in zip(witnesses,outs)]
            if observed[0]!=observed[1]:
                mismatch=dict(caller_words=[v.hex() if isinstance(v,bytes) else v for v in inputs],core=observed[0],surface=observed[1]);break
            hits[str(result[0][0])]+=1
        native={}
        for shape in (() if mismatch else ('small','boundary')):
            # The timed tape is fixed for all trials; both arms consume the same ABI and data.
            rng=random.Random(92+case_id)
            choices=[v for v in INPUTS if v<=64] if shape=='small' else [*INPUTS, *[int(n,0) for n in CONSTANTS.findall(row['core_body'])]]
            data=area/'bytes.bin'
            if buffers:
                pool=[rng.choice(buffers) for _ in range(256)]
                data.write_bytes(b''.join(b.ljust(256,b'\0') for b in pool))
                words=[w for buf in pool for w in [len(buf),*(rng.choice(choices) for _ in range(row['arity']))]]
            else:
                words=[rng.choice(choices) for _ in range(256*max(1,row['arity']))]
            file=area/'tape.bin';file.write_bytes(struct.pack('='+str(len(words))+'Q',*words))
            timed=subprocess.run([host_runner,area/'core.so',area/'surface.so',f'vive_case_{case_id}',
                str(row['arity']+(8 if buffers else 0)),file,str(rounds),str(calls),data],text=True,capture_output=True)
            if timed.returncode:
                mismatch=dict(timed_shape=shape,status=timed.returncode,stderr=timed.stderr)
                break
            seq=timed.stdout
            native[shape]=[list(map(float,line.split())) for line in seq.splitlines()]
        a,b=obj['core',case_id],obj['surface',case_id]
        report.append(dict(path=row['path'],name=row['name'],arity=row['arity'],borrowed=bool(buffers),text_bytes=[len(a),len(b)],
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
    p.add_argument('--repeat-built',help='time these comma-separated symbols again using the existing work directory')
    p.add_argument('--compiler',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    a=p.parse_args()
    paths=a.paths or production_sources()
    rows=candidates(a.base,paths)
    for row in rows:
        row['base']=a.base
    a.work.mkdir(parents=True,exist_ok=True)
    if a.repeat_built:
        names = set(a.repeat_built.split(','))
        obj = {}
        selected = []
        for i,row in enumerate(rows):
            if row['name'] in names:
                row['symbol_id'] = i
                selected.append(row)
                for arm in ('core','surface'):
                    path = a.work/arm/f'vive_case_{i}.o'
                    obj[arm,i]=instructions(path,path.with_suffix('.text'))
        rows=selected
    else:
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
