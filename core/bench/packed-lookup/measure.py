"""Measure owned packed-key tables with borrowed byte-window and copying queries."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import SEED, SIZES, invoke, measure, run
from check import colliding_keys, fold, packed_hash

KINDS = ('packed_map', 'packed_set')
CASES = [(kind, mode) for kind in KINDS for mode in range(4)]
APPS = ('vive', 'copying', 'rust', 'cpp')


def key(rank, mode):
    tail = bytes(97 + (rank + j) % 26 for j in range(1 + (rank & 3)))
    return b'r/' + (b'scan/shared/path/' if mode & 2 else b'') + f'{rank:04x}'.encode() + tail


@cache
def digest(kind, n, mode):
    h = 1
    for i in range(n):
        rank = (i * 2654435761 + 109) & (n - 1)
        if (mode & 1) and i % 4 == 0:
            h = fold(h, [31])
        else:
            k = key(rank, mode)
            h = fold(h, [len(k), k[0], k[-1]])
            if kind == 'packed_map':
                h = fold(h, [rank, rank ^ 90])
    return h


def build(out):
    cc, cxx, rust = (os.environ.get(k, v) for k, v in [('CC','clang'),('CXX','clang++'),('RUSTC','rustc')])
    cflags = ['-O3', '-march=x86-64-v3']
    rustflags = ['--edition=2021', '--crate-type=staticlib', '-Copt-level=3', '-Cpanic=abort', '-Ctarget-cpu=x86-64-v3']
    clock = CORE / 'bench/owned-vector'
    run(rust, *rustflags, HERE / 'controls.rs', '-o', out / 'rust.a')
    run(cxx, *cflags, '-std=c++20', '-c', HERE / 'controls.cpp', '-o', out / 'cpp.o')
    run(cc, *cflags, '-std=c11', '-c', clock / 'alloc_audit.c', '-o', out / 'audit.o')
    compilers = {'vive': cc, 'copying': cc, 'rust': cc, 'cpp': cxx}
    keys = [bytes(range(n)) for n in range(65)] + colliding_keys() + [key(n, mode) for n in (0,4095,65535) for mode in (0,2)]
    encoded = b''.join(struct.pack('=Q', len(k)) + k for k in keys)
    for app, obj in [('rust','rust.a'),('cpp','cpp.o')]:
        host = out / f'{app}-hash.o'
        exe = out / f'{app}-hash'
        run(cc, *cflags, f'-DHASH={app}_lookup_hash', '-c', HERE / 'check_hash.c', '-o', host)
        run(compilers[app], host, out / obj, '-lpthread', '-lm', '-ldl', '-o', exe)
        hashes = subprocess.check_output([exe], input=encoded).splitlines()
        assert list(map(int, hashes)) == list(map(packed_hash, keys)), app

    # Both Vive arms execute the same lifecycle with one different lookup import.
    # Keep the generated client's relative imports on the same module graph.
    copied = out / 'copying-lifecycle.vive'
    lifecycle = (HERE / 'lifecycle.vive').read_text()
    for source, target in [('borrowed.vive', 'copying.vive'), ('fixture.vive', 'fixture.vive')]:
        lifecycle = lifecycle.replace(f'"{source}"', json.dumps(os.path.relpath(HERE / target, out)))
    copied.write_text(lifecycle)
    for kind in KINDS:
        symbol = 'vive_' + kind
        for app, source in [('vive', HERE / 'lifecycle.vive'), ('copying', copied)]:
            unit = out / f'{kind}-{app}.c'
            unit.write_text(run(CORE / '.lake/build/bin/nativeC', 'export', source, kind + '_run', symbol).stdout)
            run(cc, *cflags, '-I', CORE / 'runtime', '-c', unit, '-o', unit.with_suffix('.o'))
        fixture = out / f'{kind}-fixture.o'
        run(cc, *cflags, '-std=c11', '-DENTRY=' + symbol, '-c', HERE / 'fixture.c', '-o', fixture)
        for app in APPS:
            obj = out / {'vive':f'{kind}-vive.o', 'copying':f'{kind}-copying.o', 'rust':'rust.a','cpp':'cpp.o'}[app]
            for auditing in (False, True):
                stem = f'{kind}-{app}' + ('-audit' if auditing else '')
                host = out / (stem + '-clock.o')
                run(cc, *cflags, '-std=c11', '-DKERNEL=lookup_run', '-DPREPARE=lookup_prepare',
                    *(['-DOWNED_ALLOC_AUDIT=1'] if auditing else []), '-c', clock / 'driver.c', '-o', host)
                run(compilers[app], host, fixture, *([out/'audit.o'] if auditing else []),
                    obj, '-pthread', '-ldl', '-lm', '-o', out / stem)
    return dict(cc=run(cc,'--version').stdout.splitlines()[0], cxx=run(cxx,'--version').stdout.splitlines()[0],
                rust=run(rust,'--version','--verbose').stdout.strip(), c_flags=cflags, rust_flags=rustflags,
                seed=SEED, libc=platform.libc_ver(), platform=platform.platform(), hash_cases_per_control=len(keys))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--source-revision', required=True)
    p.add_argument('--cpu', type=int)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    start = datetime.now(timezone.utc).isoformat()
    env = build(out)
    with (out/'allocations.tsv').open('w') as f:
        write = csv.writer(f, delimiter='\t', lineterminator='\n').writerow
        write(('case','n','mode','app','allocations','frees','resizes','size16','digest','malloc','calloc','initial_realloc'))
        for kind, mode in CASES:
            for n in (0,1,2,4,8,32,*SIZES):
                allocations = {}
                for app in APPS:
                    invoke(out,kind,n,mode,app,oracle=digest)
                    if n in SIZES:
                        _, line = invoke(out,kind,n,mode,app,audit=True,oracle=digest)
                        m,c,initial,frees,resizes,size16 = map(int, line.split())
                        allocations[app] = m+c+initial
                        assert allocations[app] == frees, (kind,n,mode,app,line)
                        write((kind,n,mode,app,m+c+initial,frees,resizes,size16,digest(kind,n,mode),m,c,initial))
                if n in SIZES:
                    assert allocations['copying'] - allocations['vive'] == n, (kind,n,mode,allocations)
    print('All four lifecycle digests and allocator counts agree; both language-control hash streams match.',flush=True)
    if args.cpu is not None:
        model = next(line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                     if line.startswith('model name'))
        env.update(cpu=args.cpu,cpu_model=model,blocks=24,repeats=4)
        measure(out,args.cpu,CASES,oracle=digest,repeats=4,apps=APPS)
    env.update(source_revision=args.source_revision, run_start_utc=start,
               run_end_utc=datetime.now(timezone.utc).isoformat())
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


if __name__ == '__main__':
    main()
