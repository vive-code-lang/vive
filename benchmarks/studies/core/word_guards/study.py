"""Compare ordinary Core calls and inline exact shifts through the public ABI."""
import argparse
import json
import os
import sys
from pathlib import Path
import random
import statistics
import subprocess
import time
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BINARY = ROOT/'core/.lake/build/bin/nativeC'
SOURCE = ROOT/'surface/tests/numeric/shifts/candidate.vive'


def run(*args, stdout=subprocess.PIPE):
    return subprocess.run(args, stdout=stdout, text=True, check=True).stdout


def time_bounds(out, source, procedure, pairs):
    from benchmarks.build import lake_for
    from benchmarks.studies.core.pass_actor import build
    core = ROOT/'core'
    actor = out/'actor'
    actor.mkdir()
    clock = build(actor, core, package='wordGuardClock', module='Clock', program='clock',
                  source=(HERE/'Clock.lean').read_text(), lake=lake_for(core, None))
    rng = random.Random(101)
    samples = {'normal': [], 'forced': []}
    witnesses = {}
    for block in range(pairs + 1):
        order = list(samples)
        rng.shuffle(order)
        for mode in order:
            elapsed, proved = map(int, run(clock, source, procedure, mode, '200').split())
            witnesses[mode] = proved
            if block:
                samples[mode].append(elapsed / 200)
    (out/'samples.json').write_text(json.dumps(dict(samples=samples, proved=witnesses))+'\n')
    print({key: statistics.median(v) for key, v in samples.items()}, witnesses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, nargs='?')
    parser.add_argument('--pairs', type=int, default=31)
    parser.add_argument('--entry', choices=['left', 'keep'], default='left')
    parser.add_argument('--bounds', nargs=2, metavar=('CORE_FILE', 'PROCEDURE'),
                        help='measure normal versus forced range analysis on an admitted procedure')
    args = parser.parse_args()
    sys.path.insert(0, str(ROOT))
    if sys.platform == 'darwin':
        os.environ.setdefault('MACOSX_DEPLOYMENT_TARGET', '14.0')
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True)
    else:
        out = Path(tempfile.mkdtemp(prefix='vive-shift-'))
    print(f'Shift artifacts in {out}', flush=True)
    if args.bounds:
        time_bounds(out, *args.bounds, args.pairs)
        return
    inline = out/'inline.vive'
    run(ROOT/'surface/vive', 'emit-core-export', SOURCE, '--entry', args.entry, '--output', inline)
    native = ROOT/'benchmarks/native'
    driver = out/'driver'
    run('clang++', '-O3', '-std=c++17', '-I', native, native/'driver.cpp', HERE/'workload.cpp',
        '-o', driver, *([] if sys.platform == 'darwin' else ['-ldl']))
    arms = {'inline': (inline, 'surface_export'), 'library': (HERE/'calls.vive', args.entry)}
    samples = {name: {'exportProcessNs': [], 'clangProcessNs': [], 'callNs': []} for name in arms}
    rng = random.Random(20261112)
    for pair in range(args.pairs + 1):
        order = list(arms)
        rng.shuffle(order)
        for name in order:
            unit, lib = out/(name+'.c'), out/(name+'.so')
            start = time.perf_counter_ns()
            with unit.open('w') as stream:
                run(BINARY, 'export', *arms[name], 'vive_shift', stdout=stream)
            emitted = time.perf_counter_ns()
            run('clang', '-O3', '-shared', '-fPIC', '-I', ROOT/'core/runtime', unit, '-o', lib)
            compiled = time.perf_counter_ns()
            calls = 2000000
            ns, _ = run(driver, args.entry, lib, 'vive_shift', str(calls), str(2909+pair)).split()
            if pair:
                for metric, value in zip(samples[name], [emitted-start, compiled-emitted, int(ns)/calls]):
                    samples[name][metric].append(value)
    (out/'samples.json').write_text(json.dumps(samples) + '\n')
    print(json.dumps({name: {key: statistics.median(x) for key, x in data.items()}
                      for name, data in samples.items()}, indent=2))


if __name__ == '__main__':
    main()
