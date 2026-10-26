"""Measure complete alternating weaves against idiomatic zipped Rust and C++."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
from pathlib import Path
import random
import sys

from check import expected
from check_measured import program

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / 'bench/algorithms'))
from measure import CLOCK, MASK, SEED, invoke, run
sys.path.insert(0, str(HERE.parent))
from bench import balanced_orders

BRIDGE = """#include <stdbool.h>
#include <stdint.h>
extern bool vive_weave(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool run_weave(uint64_t n, uint64_t mode, uint64_t *out) {
    return vive_weave(n, mode ? n / 8 : 0, mode ? 3 : n / 2, UINT64_MAX, n, out);
}
"""
METHODS = ('parent', 'candidate', 'rust', 'cpp')


@cache
def digest(kind, n, mode):
    return expected('base', n, n // 8 if mode else 0, 3 if mode else n // 2, MASK, n)


def main(args):
    os.sched_setaffinity(0, {args.cpu})
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    cc, cxx, rust = (os.environ.get(key, default) for key, default in
                     [('CC', 'clang'), ('CXX', 'clang++'), ('RUSTC', 'rustc')])
    flags = ['-O3', '-march=x86-64-v3']
    rflags = ['--edition=2021', '--crate-type=staticlib', '-Copt-level=3', '-Ctarget-cpu=x86-64-v3', '-Cpanic=abort']
    source = args.source
    bridge = BRIDGE
    if args.incoming:
        source = out / 'measured.vive'
        # Three skipped words make the visible data start at 17, as in the controls.
        source.write_text(program(args.incoming, False, seed=14))
        bridge = bridge.replace('UINT64_MAX, n, out', 'UINT64_MAX, 3, out')
    (out / 'bridge.c').write_text(bridge)
    run(cc, *flags, '-std=c11', '-c', out / 'bridge.c', '-o', out / 'bridge.o')
    run(cc, *flags, '-std=c11', '-c', CLOCK / 'alloc_audit.c', '-o', out / 'audit.o')
    for label in ('parent', 'candidate'):
        unit = out / (label + '.c')
        unit.write_text(run(getattr(args, label), 'export', source, 'run', 'vive_weave').stdout)
        run(cc, *flags, '-std=c11', '-I', CORE / 'runtime', '-c', unit, '-o', out / (label + '.o'))
    run(cxx, *flags, '-std=c++20', '-c', HERE / 'weave.cpp', '-o', out / 'cpp.o')
    run(rust, *rflags, HERE / 'weave.rs', '-o', out / 'rust.a')
    cases = [(n, mode) for n in (4096, 65536) for mode in (0, 1)]
    for audit in (False, True):
        clock = out / ('clock-audit.o' if audit else 'clock.o')
        run(cc, *flags, '-std=c11', '-DKERNEL=run_weave', *(['-DOWNED_ALLOC_AUDIT=1'] if audit else []),
            '-c', CLOCK / 'driver.c', '-o', clock)
        for label in METHODS:
            obj = out / ('rust.a' if label == 'rust' else label + '.o')
            link = cxx if label == 'cpp' else cc
            run(link, clock, *([out / 'audit.o'] if audit else []), out / 'bridge.o', obj,
                '-pthread', '-lm', '-ldl', '-o', out / ('weave-' + label + ('-audit' if audit else '')))

    def call(label, n, mode, count=1, audit=False):
        return invoke(out, 'weave', n, mode, label, count, audit, oracle=digest)

    with (out / 'allocations.tsv').open('w') as handle:
        writer = csv.writer(handle, delimiter='\t', lineterminator='\n')
        writer.writerow(['n', 'mode', 'method', 'allocations', 'frees', 'digest'])
        for name in METHODS:
            for n in (0, 1, 3, 7, 17):
                for mode in (0, 1):
                    call(name, n, mode)
            for n, mode in cases:
                _, note = call(name, n, mode, audit=True)
                m, c, a, frees, _, _ = map(int, note.split())
                assert m + c + a == frees
                writer.writerow([n, mode, name, m + c + a, frees, digest('weave', n, mode)])

    rng = random.Random(SEED)
    started = datetime.now(timezone.utc).isoformat()
    for n, mode in cases:
        for name in METHODS:
            call(name, n, mode, 8)
    with (out / 'timings.tsv').open('w', buffering=1) as handle:
        writer = csv.writer(handle, delimiter='\t', lineterminator='\n')
        writer.writerow(['trial', 'n', 'mode', 'position', 'method', 'cpu', 'repeats', 'elapsed_ns', 'digest'])
        for cycle in range(6):
            orders = balanced_orders(list(METHODS))
            rng.shuffle(orders)
            for pos, order in enumerate(orders):
                for n, mode in rng.sample(cases, len(cases)):
                    repeats = 128 if n == 4096 else 24
                    for j, name in enumerate(order):
                        ns, _ = call(name, n, mode, repeats)
                        writer.writerow([4 * cycle + pos, n, mode, j, name, args.cpu, repeats, ns,
                                         digest('weave', n, mode)])
    env = dict(parent=args.parent_revision, candidate=args.candidate_revision, cpu=args.cpu, seed=SEED, incoming=args.incoming, source=source.name,
               cc=run(cc, '--version').stdout.splitlines()[0], cxx=run(cxx, '--version').stdout.splitlines()[0],
               rust=run(rust, '--version', '--verbose').stdout.strip(), c_flags=flags, rust_flags=rflags,
               started=started, finished=datetime.now(timezone.utc).isoformat())
    (out / 'environment.json').write_text(json.dumps(env, indent=2) + '\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('parent', 'candidate', 'out'):
        p.add_argument('--' + name, type=Path, required=True)
    for name in ('parent', 'candidate'):
        p.add_argument('--' + name + '-revision', required=True)
    sources = p.add_mutually_exclusive_group()
    sources.add_argument('--source', type=Path, default=HERE / 'weave.vive', help='equivalent five-word weave source')
    sources.add_argument('--incoming', choices=('owner', 'span'), help='measure the input length inside a nested caller')
    p.add_argument('--cpu', type=int, required=True)
    main(p.parse_args())
