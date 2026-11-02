"""Check matched digests, then time all three implementations on one Linux CPU."""
import argparse
import csv
from collections import deque
import itertools
import json
import os
from pathlib import Path
import random
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
RUNTIME = CORE / 'runtime'
CASES = ('vector', 'deque', 'map', 'vector_reserved', 'map_reserved')
APPS = ('vive', 'cpp', 'rust')
BACKEND = CORE / '.lake/build/bin/nativeC'

def run(*args, **kw):
    return subprocess.run(args, cwd=CORE, check=True, **kw)

def output(*args):
    return run(*args, text=True, stdout=subprocess.PIPE).stdout

def source(out, case):
    base = case.removesuffix('_reserved')
    original = HERE / f'{base}.vive'
    if case == base:
        return original
    # Only the constructor changes: all timed operations use the original source.
    lib, slot = ('vec', 'index') if base == 'vector' else ('map', 'key')
    body = original.read_text().replace(f'  call {lib}_init ', f'  set {slot} n\n  call {lib}_with_capacity ')
    path = out / f'{case}.vive'
    body = body.replace('import ../../std/', f'import {os.path.relpath(CORE / "std", out)}/')
    path.write_text(body)
    return path


def build(out):
    run('lake', 'build', 'nativeC')
    cc, cxx = os.getenv('CC', 'clang'), os.getenv('CXX', 'clang++')
    flags = ['-O3', '-march=x86-64-v3', '-I', RUNTIME]
    run(cc, *flags, '-DVIVE_OBSERVE=1', '-c', RUNTIME/'runtime.c', '-o', out/'runtime.o')
    run(cc, *flags, '-c', CORE/'bench/ordinary/clock.c', '-o', out/'clock.o')
    run(cxx, *flags, '-std=c++20', '-c', HERE/'containers.cpp', '-o', out/'cpp.o')
    run('rustc', '--edition=2021', '--crate-type=staticlib', '-Copt-level=3',
        '-Cpanic=abort', '-Ctarget-cpu=x86-64-v3', HERE/'containers.rs', '-o', out/'librust.a')
    for case in CASES:
        src = out/f'{case}.c'
        src.write_text(output(BACKEND, "--observe", source(out, case)))
        run(cc, *flags, '-DVIVE_OBSERVE=1', '-std=c11', '-c', src, '-o', out/f'{case}.o')
        run(cc, *flags, '-DCASE=run_'+case, '-c', HERE/'ref_main.c', '-o', out/f'{case}-ref.o')
        objects = {'vive': [out/f'{case}.o', out/'runtime.o'],
                   'cpp': [out/f'{case}-ref.o', out/'cpp.o'],
                   'rust': [out/f'{case}-ref.o', out/'librust.a']}
        for app in APPS:
            linker = cxx if app == 'cpp' else cc
            exe = out/f'{case}-{app}'
            run(linker, *objects[app], '-pthread', '-ldl', '-lm', '-o', exe)
            run(linker, *objects[app], out/'clock.o', '-Wl,--wrap=main', '-pthread',
                '-ldl', '-lm', '-o', str(exe)+'-clock')

def oracle(case, n):
    mask = (1 << 64) - 1
    state, pos, digest = 17, 0, 0
    def fold(v):
        nonlocal digest
        digest = (digest * 33 + v) & mask
    def next_word():
        nonlocal state
        state = (state * 1664525 + 1013904223) & mask
        return state
    if case.startswith('map'):
        stride = 11400714819323198485
        keys = [(i * stride) & mask for i in range(n)]
        m = {k: (k + 11) & mask for k in keys}
        for _ in range(n):
            pos = (5 * pos + 1) & (n - 1)
            key = keys[pos]
            fold(m[key])
            m[key] ^= 255
        for key in keys:
            fold(m.pop(key))
    elif case.startswith('vector'):
        items = [next_word() for _ in range(n)]
        for _ in range(n):
            pos = (5 * pos + 1) & (n - 1)
            fold(items[pos])
        for v in reversed(items):
            fold(v)
    else:
        items = deque(next_word() for _ in range(n))
        for _ in range(n // 2):
            fold(items.popleft())
        for _ in range(n):
            items.appendleft(next_word())
        while items:
            fold(items.pop())
    return digest


def verify(out):
    for case in CASES:
        program = source(out, case)
        for flags in ([], ['--branch-false']):
            native = json.loads(output(out/f'{case}-vive', *flags))
            assert native['status'] == 'ok', (case, flags)
            digest, = [r['word'] for r in native['rows'] if r['word'] is not None]
            assert digest == oracle(case, 65536 if flags else 32), (case, flags, digest)
            for row in native['rows']:
                assert row['receipts'] == list(reversed(range(row['next']))) and not row['saved']
            for app in ('cpp', 'rust'):
                assert int(output(out/f'{case}-{app}', *flags)) == digest, (case, app, flags)
            if not flags:
                assert native == json.loads(output(BACKEND, 'reference', program, '--observe'))
        print(f'{case}: Python, native code, C++ and Rust agree; small case matches Lean', flush=True)

def measure(out, cpu, blocks, repeats):
    os.sched_setaffinity(0, {cpu})
    def elapsed(case, app):
        r = run(out/f'{case}-{app}-clock', '--branch-false', stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE, text=True, env={**os.environ, 'WALK_REPEATS': str(repeats)})
        return int(r.stderr)
    rng = random.Random(20261025)
    orders = {case: [] for case in CASES}
    for case in CASES:
        for app in APPS:
            elapsed(case, app)
        while len(orders[case]) < blocks:
            cycle = list(itertools.permutations(APPS))
            rng.shuffle(cycle)
            orders[case].extend(cycle)
    times = {case: {app: [] for app in APPS} for case in CASES}
    with (out/'timings.tsv').open('w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['block', 'case', 'order', 'app', 'repeats', 'elapsed_ns'])
        for block in range(blocks):
            cases = list(CASES)
            rng.shuffle(cases)
            for case in cases:
                for order, app in enumerate(orders[case][block]):
                    ns = elapsed(case, app)
                    w.writerow([block, case, order, app, repeats, ns])
                    times[case][app].append(ns / repeats)
    for case, readings in times.items():
        for app, vals in readings.items():
            ratios = [a/b for a,b in zip(readings['vive'], vals)]
            q1, _, q3 = statistics.quantiles(ratios, method='inclusive')
            print(f'{case} {app} {statistics.median(vals)/1e6:.3f} ms; Vive/{app}: '
                  f'{statistics.median(ratios):.3f}x [{q1:.3f}, {q3:.3f}]')

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--cpu', type=int, required=True)
    p.add_argument('--blocks', type=int, default=24)
    p.add_argument('--repeats', type=int, default=8)
    args = p.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    build(args.out)
    verify(args.out)
    measure(args.out, args.cpu, args.blocks, args.repeats)
