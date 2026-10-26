"""Compare complete vector lifecycles with an independently built previous Core."""
import argparse
import csv
from datetime import datetime, timezone
import itertools
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(HERE))
from measure import digest

ARMS = ('vive', 'previous', 'rust', 'cpp')
KINDS = ('ordered_edits', 'swap_edits')
SEED = 20261026
MASK = 2**64 - 1


def main(args):
    out = args.out.resolve()
    if args.previous_artifacts and out == args.previous_artifacts.resolve():
        raise ValueError('output must differ from the retained previous-artifact directory')
    out.mkdir(parents=True, exist_ok=True)
    commands = []

    def run(argv):
        argv = list(map(str, argv))
        p = subprocess.run(argv, cwd=CORE, text=True, capture_output=True)
        commands.append(dict(argv=argv, cwd=str(CORE), exit=p.returncode,
                             stdout=p.stdout, stderr=p.stderr))
        (out/'commands.json').write_text(json.dumps(commands, indent=2)+'\n')
        p.check_returncode()
        return p.stdout

    cc = os.getenv('CC', 'clang')
    cxx = os.getenv('CXX', 'clang++')
    rust = os.getenv('RUSTC', 'rustc')
    flags = ['-O2']
    if args.previous_artifacts:
        prior_env = json.loads((args.previous_artifacts/'environment.json').read_text())
        assert prior_env['source_revision'] == args.previous_revision
        assert prior_env['c_flags'] == flags
        (out/'previous-environment.json').write_text(json.dumps(prior_env, indent=2)+'\n')
    started = datetime.now(timezone.utc).isoformat()
    run([cxx, *flags, '-std=c++20', '-c', HERE/'controls.cpp', '-o', out/'cpp.o'])
    run([rust, '--edition=2021', '--crate-type=staticlib', '-Copt-level=2', '-Cpanic=abort',
         HERE/'controls.rs', '-o', out/'rust.a'])
    for kind in KINDS:
        for arm, core in (('vive', CORE), ('previous', args.previous_core)):
            unit = out/f'{kind}-{arm}.c'
            if arm == 'previous' and args.previous_artifacts:
                prior = args.previous_artifacts.resolve()
                shutil.copy2(prior/f'{kind}-vive.c', unit)
                shutil.copy2(prior/f'{kind}-vive.o', out/f'{kind}-previous.o')
                continue
            core = core.resolve()
            unit.write_text(run([core/'.lake/build/bin/nativeC', 'export',
                                 core/'bench/vector-shifts'/f'{kind}.vive', f'{kind}_run', f'vive_{kind}']))
            run([cc, *flags, '-std=c11', '-I', core/'runtime', '-c', unit, '-o', out/f'{kind}-{arm}.o'])
        for arm in ARMS:
            symbol = ('vive_' if arm in ('vive', 'previous') else 'run_') + kind
            clock = out/f'{kind}-{arm}-clock.o'
            run([cc, *flags, '-std=c11', f'-DKERNEL={symbol}', '-c',
                 CORE/'bench/owned-vector/driver.c', '-o', clock])
            obj = out/f'{kind}-{arm}.o' if arm in ('vive', 'previous') else out/('rust.a' if arm == 'rust' else 'cpp.o')
            run([cxx if arm == 'cpp' else cc, clock, obj, '-pthread', '-lm', '-o', out/f'{kind}-{arm}'])

    def invoke(kind, n, mode, arm, repeats):
        observed, elapsed = map(int, run([out/f'{kind}-{arm}', n, mode, repeats]).split())
        assert observed == (digest(kind, n, mode) * repeats & MASK), (kind, n, mode, arm, observed)
        return observed, elapsed

    for kind, n, mode, arm in itertools.product(KINDS, (0, 1, 2, 4, 16, 4096, 65536), (0, 1), ARMS):
        invoke(kind, n, mode, arm, 1)
    cases = list(itertools.product(KINDS, (4096, 65536), (0, 1)))
    rng = random.Random(SEED)
    orders = {}
    for case in cases:
        orders[case] = list(itertools.permutations(ARMS))
        rng.shuffle(orders[case])
        for arm in ARMS:
            invoke(*case, arm, args.repeats)
    with (out/'timings.tsv').open('w', buffering=1) as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(('block', 'case', 'n', 'mode', 'position', 'arm', 'repeats', 'elapsed_ns', 'digest'))
        for block in range(24):
            rng.shuffle(cases)
            for case in cases:
                for position, arm in enumerate(orders[case][block]):
                    observed, elapsed = invoke(*case, arm, args.repeats)
                    w.writerow((block, *case, position, arm, args.repeats, elapsed, observed))
    env = dict(source_revision=args.source_revision, previous_revision=args.previous_revision,
               platform=platform.platform(), machine=platform.machine(), seed=SEED,
               c_flags=flags, rust_flags=['-Copt-level=2', '-Cpanic=abort'],
               cc=run([cc, '--version']).splitlines()[0], cxx=run([cxx, '--version']).splitlines()[0],
               rust=run([rust, '--version', '--verbose']), blocks=24, repeats=args.repeats,
               run_start_utc=started, run_end_utc=datetime.now(timezone.utc).isoformat(),
               boundary='Construction, up to 64 edits, full digest and destruction; no prepared inputs',
               affinity='OS scheduled; no CPU pinning requested')
    if args.previous_artifacts:
        env['previous_artifacts'] = str(args.previous_artifacts.resolve())
    (out/'environment.json').write_text(json.dumps(env, indent=2)+'\n')
    print('All four arms agree; 768 balanced timing rows retained.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    prior = parser.add_mutually_exclusive_group(required=True)
    prior.add_argument('--previous-core', type=Path)
    prior.add_argument('--previous-artifacts', type=Path,
                       help='retained compare.py output with prior Vive C and objects at the same flags')
    parser.add_argument('--previous-revision', required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--repeats', type=int, default=4)
    main(parser.parse_args())
