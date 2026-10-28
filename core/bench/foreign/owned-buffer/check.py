"""Compile the trusted transfer, then observe the original allocation through a real pipe read."""
import argparse
import errno
import itertools
import json
import time
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[2]
MAX=(1<<64)-1
GENERATIONS=(0,1,1<<32,MAX-1,MAX)
SHAPES=((0,0),(1,0),(3,0),(7,0),(8,0),(0,1))

COMMANDS=[]

def run(args, *, cwd=CORE, input=None, status=0):
    argv=list(map(str,args))
    started=time.time_ns()
    with subprocess.Popen(argv,cwd=cwd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True) as child:
        try:
            stdout,stderr=child.communicate(input,timeout=120)
        except subprocess.TimeoutExpired:
            child.kill()
            child.communicate()
            raise
        p=subprocess.CompletedProcess(argv,child.returncode,stdout,stderr)
        COMMANDS.append(dict(argv=argv,pid=child.pid,start_ns=started,end_ns=time.time_ns(),status=child.returncode))
    if p.returncode!=status:
        raise RuntimeError((args,p.returncode,p.stdout[-500:],p.stderr[-1200:]))
    return p

def expected(m,g,payload,initial,width,error,pending,stale,deny):
    if deny:
        return [0,*([29]*6),1,0,0,0,0,0,0,0,0,0,0]
    if m==0:
        return [1,initial,0,0,0,0,g,1,1,0,0,0,0,0,0,0,0,initial]
    raw=bytearray(initial.to_bytes(8,sys.byteorder))
    if not error: raw[:width]=payload.to_bytes(8,sys.byteorder)[:width]
    value=77 if m==3 else int.from_bytes(raw,sys.byteorder)
    marked=int(m in (3,4,5,7))
    return [1,value,width if not error else 0,errno.EBADF if error else 0,marked,int(g<MAX),
            g+1 if g<MAX else 0,1,1,1,1,1,int(m in (2,7)),int(m in (3,5,6)),pending,stale,0,value]

def matrix():
    rows=[]
    for m,g in itertools.product(range(8),GENERATIONS):
        for (width,error),(pending,stale) in itertools.product(SHAPES,((0,0),(1,0),(0,1),(1,1))):
            payload=(0xFEDCBA9876543210 ^ g ^ m)
            initial=(0xD4C3B2A19080706B ^ g ^ (m<<7))
            rows.append((m,g,payload,initial,width,error,pending,stale,0))
        rows.append((m,g,23,11,8,0,1,1,1))
    return rows

def check(work):
    os.environ['VIVE_STDLIB']=str(CORE/'std')
    native=CORE/'.lake/build/bin/nativeC'
    source=HERE/'read.vive'
    grants=['--trust-foreign-module',source]
    checked=run([CORE/'.lake/build/bin/vive','check',source])
    (work/'admission.txt').write_text(checked.stdout)
    unit=run([native,'export',source,'probe','vive_owned_provider',*grants])
    (work/'checked.c').write_text(unit.stdout)
    inputs=matrix()
    raw=''.join(' '.join(map(str,row))+'\n' for row in inputs)
    (work/'inputs.tsv').write_text(raw)
    gcc=os.environ.get('VIVE_GCC','gcc')
    clang=os.environ.get('VIVE_CLANG','clang')
    cc_san=os.environ.get('VIVE_CLANG_SAN',clang)
    profiles=[
        ('gcc',gcc,['-O3','-DNDEBUG','-flto']),('clang',clang,['-O3','-DNDEBUG','-flto','-fuse-ld=gold']),
        ('gcc-san',gcc,['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie']),
        ('clang-san',cc_san,['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all','-no-pie'])]
    for name,cc,opts in profiles:
        exe=work/name
        run([cc,'-std=c11',*opts,'-I',CORE/'runtime','-I',work,HERE/'host.c','-pthread','-o',exe])
        observed=run([exe],input=raw).stdout
        (work/(name+'.tsv')).write_text(observed)
        lines=[list(map(int,row.split())) for row in observed.splitlines()]
        assert len(lines)==len(inputs)
        for case,row in zip(inputs,lines):
            m,g,_,_,w,e,p,s,d=case
            assert row[:7]==[m,g,w,e,p,s,d]
            assert row[7:-12]==expected(*case),(name,case,row)
            pid,tid,start,complete,joined,published=row[-12:-6]
            if m and not d:
                assert pid!=tid and tid>0 and 0<start<=complete<=joined<=published
            else:
                assert pid>0 and [tid,start,complete,joined,published]==[0]*5
            actual_read = [-1,errno.EBADF] if e else [w,0]
            assert row[-6:-4]==(actual_read if m and not d else [0,0])
            addr,start,worker,end=row[-4:]
            if d: assert addr==start==worker==end==0
            elif not m: assert addr and start==worker==end==0
            else: assert addr and addr==start==worker==end
        print(name,len(lines),'calls matched storage transfers, POSIX statuses and receipt orders')
    import pair
    pair.check(CORE,HERE,work,run,profiles)
    import admission
    admission.check(CORE,work,source,run)
    (work/'commands.jsonl').write_text(''.join(json.dumps(item)+'\n' for item in COMMANDS))
    return len(inputs)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True,exist_ok=True)
        check(args.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix='vive-physical-read-') as path: check(Path(path))
