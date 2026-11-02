#!/usr/bin/env python3
"""Measure scalar output staging in the recursive Core export and check its failure behavior."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from zero_control import build, check_faults, products

HERE = Path(__file__).resolve().parent
BENCH = HERE.parents[2] / 'bench'


def instructions(arms, directory, cc):
    directory.mkdir()
    counter = directory / 'count'
    subprocess.run([cc, '-O3', HERE / 'zero_ir.c', '-ldl', '-o', counter], check=True)
    counts = []
    for name, (library, symbol) in arms.items():
        samples = {}
        for calls in (128, 256):
            target = directory / f'{name}-{calls}'
            with target.with_suffix('.witness').open('w') as stream:
                subprocess.run(['valgrind', '--tool=callgrind', '--instr-atstart=no', '--cache-sim=no', '--branch-sim=no',
                                '--callgrind-out-file=' + str(target) + '.cg', '--log-file=' + str(target) + '.vg',
                                counter, library, symbol, str(calls)], stdout=stream, check=True)
            profile = Path(str(target) + '.cg.1').read_text()
            if not re.search(r'^events: Ir$', profile, re.M):
                raise ValueError('expected the instruction-only marked activation call profile')
            samples[calls] = int(re.search(r'^totals: (\d+)$', profile, re.M)[1])
        counts.append(dict(arm=name, marked_Ir=samples, incremental_Ir_per_call=(samples[256] - samples[128]) / 128))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--built', type=Path, help='reuse the output of bench check for the activation frames kernel')
    parser.add_argument('--prepared', type=Path, help='reuse the output of bench prepare')
    parser.add_argument('--controls', type=Path, help='reuse the two control libraries and failure checker from a prior build')
    parser.add_argument('--before', type=Path, help='comparison compiler checkout passed to bench check')
    parser.add_argument('--after', type=Path, help='post-unification compiler checkout passed to bench check')
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--blocks', type=int, default=4)
    parser.add_argument('--sample-ms', type=float, default=2)
    parser.add_argument('--seeds', type=int, nargs='+', default=[4107])
    parser.add_argument('--counter', action='store_true', help='also count marked guest instructions with Linux Callgrind')
    parser.add_argument('--full', action='store_true', help='time all six recursive depths')
    parser.add_argument('--check-only', action='store_true', help='verify all 45 allocation-failure positions without timing')
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-output-staging-') as scratch:
        out = (args.artifacts or Path(scratch)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        built = args.built.resolve() if args.built else out / 'build'
        if not args.built:
            command = [BENCH, 'check', 'core-activation-frames-*', '--out', built]
            for flag, value in [('--prepared', args.prepared), ('--before', args.before), ('--after', args.after)]:
                if value:
                    command += [flag, value]
            subprocess.run(command, check=True)
        manifest = json.loads((built / 'build.json').read_text())
        if args.controls:
            controls = args.controls.resolve()
            variants, witness = products(controls), check_faults(controls)
        else:
            prepared = args.prepared or Path(manifest['prepared'])
            variants, witness = build(prepared, built, out / 'controls', args.cc)
        elapsed, counts = [], []
        if not args.check_only:
            pattern = 'core-activation-frames-*' if args.full else 'core-activation-frames-0'
            for seed in args.seeds:
                dest = out / ('seed-' + str(seed))
                command = [BENCH, 'run', pattern, '--built', built, '--out', dest, '--blocks', str(args.blocks),
                           '--sample-ms', str(args.sample_ms), '--seed', str(seed)]
                for name, image in variants.items():
                    command += ['--variant', name, image]
                subprocess.run(command, check=True)
                elapsed.append(json.loads((dest / 'results.json').read_text()))
            if args.counter:
                arms = {name: (info['library'], info['symbol']) for name, info in manifest['products']['activation_frames']['arms'].items()}
                arms.update({name: (image, 'vive_bench_activation_frames') for name, image in variants.items()})
                counts = instructions(arms, out / 'counters', args.cc)
        report = json.dumps(dict(study='core-activation-output-staging', failure_witness=witness,
                                 timings=elapsed, counters=counts), indent=2) + '\n'
        if args.report:
            args.report.write_text(report)
        else:
            print(report, end='')


if __name__ == '__main__':
    main()
