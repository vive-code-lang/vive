"""Compare owned byte-key pairs and complete B-tree ingestion plus prefix scans."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
from pathlib import Path
import platform
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK, SEED, SIZES, invoke, measure, run

CASES = [('packed_pairs', mode) for mode in range(4)] + [('prefix_map', mode) for mode in range(8)]


def data(n, mode):
    keys = []
    for i in range(n):
        rank = ((i * 2654435761 + 109) & (n-1)) if mode & 1 else i
        group = bytes([ord('t'), rank >> 8])
        shared = b'\x00\xff' * 8 if mode & 2 else b''
        tail = bytes((rank + j*31) & 255 for j in range(1+(rank % 4)))
        keys.append(group + shared + rank.to_bytes(4, 'big') + tail)
    return keys


def fold(h, values):
    for v in values:
        h = (h*33+v) & MASK
    return h


@cache
def digest(kind, n, mode):
    keys = data(n, mode)
    if kind == 'packed_pairs':
        h = 0
        for i, x in enumerate(keys):
            y = keys[(i+1) % n]
            order = int(x >= y) + int(x > y)
            value = fold(order, (x.startswith(y), y.startswith(x), len(x), *x, len(y), *y))
            h = fold(h, (value,))
        return h
    query = b't' if mode & 4 else bytes((ord('t'), (n-1) >> 9 if n else 0))
    limit = n if mode & 4 else 64
    matching = [(k,i) for k,i in sorted(zip(keys,range(n))) if k.startswith(query)][:limit]
    h = 1
    for k,i in matching:
        h = fold(h, (len(k),*k,i))
    return fold(h, (len(matching),))


def build(out):
    cc, cxx, rust = (os.getenv(k,v) for k,v in [('CC','clang'),('CXX','clang++'),('RUSTC','rustc')])
    cflags = ['-O3','-march=x86-64-v3']
    rustflags = ['--edition=2021','--crate-type=staticlib','-Copt-level=3','-Cpanic=abort','-Ctarget-cpu=x86-64-v3']
    clock = CORE/'bench/owned-vector'
    run(rust,*rustflags,HERE/'controls.rs','-o',out/'rust.a')
    run(cxx,*cflags,'-std=c++20','-c',HERE/'controls.cpp','-o',out/'cpp.o')
    run(cc,*cflags,'-std=c11','-c',clock/'alloc_audit.c','-o',out/'audit.o')
    for kind, entry, symbol in [('packed_pairs','packed_case','vive_packed_pair'),('prefix_map','prefix_map','vive_packed_index')]:
        c = out/f'{kind}.c'
        c.write_text(run(CORE/'.lake/build/bin/nativeC','export',HERE/'probe.vive',entry,symbol).stdout)
        run(cc,*cflags,'-std=c11','-I',CORE/'runtime','-c',c,'-o',out/f'{kind}.o')
        fixture = out/f'{kind}-input.o'
        run(cc,*cflags,'-std=c11',*(['-DPAIRS'] if kind == 'packed_pairs' else []),'-c',HERE/'fixture.c','-o',fixture)
        for name,link,obj in [('vive',cc,out/f'{kind}.o'),('cpp',cxx,out/'cpp.o'),('rust',cc,out/'rust.a')]:
            for audit in (False,True):
                stem = f'{kind}-{name}'+('-audit' if audit else '')
                host = out/f'{stem}-clock.o'
                run(cc,*cflags,'-std=c11','-DKERNEL=packed_run','-DPREPARE=packed_prepare',
                    *(['-DOWNED_ALLOC_AUDIT=1'] if audit else []),'-c',clock/'driver.c','-o',host)
                run(link,host,fixture,*([out/'audit.o'] if audit else []),obj,'-pthread','-lm','-ldl','-o',out/stem)
    return dict(cc=run(cc,'--version').stdout.splitlines()[0],cxx=run(cxx,'--version').stdout.splitlines()[0],
                rust=run(rust,'--version','--verbose').stdout.strip(),c_flags=cflags,rust_flags=rustflags,
                platform=platform.platform(),libc=platform.libc_ver(),seed=SEED)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--source-revision',required=True)
    parser.add_argument('--cpu',type=int)
    args=parser.parse_args()
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    start=datetime.now(timezone.utc).isoformat()
    env=build(out)
    with (out/'allocations.tsv').open('w') as f:
        write=csv.writer(f,delimiter='\t',lineterminator='\n').writerow
        write(('case','n','mode','app','allocations','frees','resizes','size16','digest','malloc','calloc','initial_realloc'))
        for kind,mode in CASES:
            for n in (0,1,2,4,16,32,*SIZES):
                for app in ('vive','rust','cpp'):
                    invoke(out,kind,n,mode,app,oracle=digest)
                    if n in SIZES:
                        _,line=invoke(out,kind,n,mode,app,audit=True,oracle=digest)
                        m,c,initial,frees,resizes,size16=map(int,line.split())
                        assert m+c+initial==frees, (kind,n,mode,app,line)
                        write((kind,n,mode,app,m+c+initial,frees,resizes,size16,digest(kind,n,mode),m,c,initial))
    print('Vive, Rust and C++ matched the independent byte oracle and all allocation audits balanced.',flush=True)
    if args.cpu is not None:
        env.update(cpu=args.cpu,cpu_model=next(line.split(':',1)[1].strip() for line in
                   Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),blocks=24,repeats=4)
        measure(out,args.cpu,CASES,digest,repeats=4)
    env.update(source_revision=args.source_revision,run_start_utc=start,run_end_utc=datetime.now(timezone.utc).isoformat())
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


if __name__ == '__main__':
    main()
