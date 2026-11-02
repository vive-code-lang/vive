"""Reissue the instruction observations retained alongside the two string clock tables."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.stdlib.xatu_source_clocks.prepare import CACHE, PINS, RECORDS
from benchmarks.studies.stdlib.utf8_marked.run import instruction_count


def build(args, role):
    source = args.cache / 'inputs' / PINS['text_sources']['fixed'] / 'core/bench'
    dest = args.output / role
    dest.mkdir(parents=True, exist_ok=True)
    meter = dest / 'meter.o'
    subprocess.run([args.cc, '-O3', '-march=x86-64-v3', '-c', source / 'utf8-owned-bytes/meter.c', '-o', meter], check=True)
    unit = args.cache / 'objects' / (PINS['text_sources'][role][:9] + '-' + PINS['text_issuers'][role][:9] + '.o')
    subprocess.run(['ar', 'rcs', dest / 'libsearch.a', unit, meter, args.cache / 'objects/cpp.o'], check=True)
    exe = dest / 'run'
    subprocess.run([args.rustc, '--edition=2021', '-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3',
                    source / 'utf8-mutate/search_regions.rs', '-L', dest, '-l', 'static=search', '-l', 'stdc++', '-o', exe], check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=('search', 'split'))
    parser.add_argument('--cache', type=Path, default=CACHE)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--valgrind', default='valgrind')
    args = parser.parse_args()
    rows = RECORDS['search']['qualifier']
    inputs = {r['case']: r for r in rows}
    if args.family == 'search':
        jobs = [(r['case'], 'fixed', arm, r[arm]) for r in rows for arm in ('vive', 'cpp', 'rust')]
    else:
        jobs = []
        for case, row in RECORDS['split']['qualifier'].items():
            jobs.extend((case, role, 'vive', value) for role, value in row['native_ir'].items())
            jobs.append((case, 'fixed', 'rust', row['rust']))
    executables = {role: build(args, role) for role in {job[1] for job in jobs}}
    report = []
    for case, role, arm, original in jobs:
        trace = args.output / f'{case}-{role}-{arm}.callgrind'
        with tempfile.TemporaryDirectory(dir=args.output) as temporary:
            program, cwd = executables[role], None
            if args.family == 'search':
                # Rust allocates strings for argv before constructing the measured strings.
                # Preserve the original program argument's size and its allocation class.
                name = 'p' * (inputs[case]['counter_program_arg0_bytes'] - 2)
                (Path(temporary) / name).symlink_to(program.resolve())
                program, cwd = './' + name, temporary
            proc = subprocess.run([args.valgrind, '--tool=callgrind', '--instr-atstart=no', '--quiet',
                                   '--callgrind-out-file=' + str(trace.resolve()), program, arm, *map(str, inputs[case]['args'])],
                                  cwd=cwd, capture_output=True, text=True, check=True)
        frame = proc.stdout.strip()
        if frame != inputs[case]['frame']:
            raise ValueError(f'{case} {role} {arm} returned {frame!r}')
        report.append({'case': case, 'role': role, 'arm': arm, 'frame': frame,
                       'original_guest_instructions': original, 'fresh_guest_instructions': instruction_count(trace)})
    (args.output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'observations': len(report), 'exact_original_counts': sum(r['original_guest_instructions'] == r['fresh_guest_instructions'] for r in report)}))


if __name__ == '__main__':
    main()
