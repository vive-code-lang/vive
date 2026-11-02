"""Run the original checked typed/split FIFO entries on cloned Rust76 documents."""
import argparse
from collections import defaultdict
import gzip
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / 'benchmarks/cases/stdlib/queues/std_queue_bounded_fifo'))
sys.path.insert(0, str(HERE))
import component
from products import FUNCTIONS, ROLES, prepare, rust_tools, symbols

ARMS = ('rust', 'cpp', 'window', 'split')
WIDTHS = (1, 2, 65, 1025)


def history():
    data = component.receipt('split-entry/timing.jsonl.gz')
    return [json.loads(line) for line in gzip.decompress(data).splitlines()]


def schedule(args, source):
    if args.full:
        jobs = [(r['stage'], r['arm'], r['n'], r['width'], r['block'], r['repeats']) for r in source]
    else:
        jobs = []
        for i, width in enumerate(WIDTHS):
            for block in range(args.blocks):
                offset = (i + block) % len(ARMS)
                for arm in ARMS[offset:] + ARMS[:offset]:
                    jobs.append(('full', arm, 4096, width, block, args.calls))
    if args.width is not None:
        jobs = [r for r in jobs if r[3] == args.width]
    if args.seed is not None:
        groups = defaultdict(list)
        for job in jobs:
            groups[job[0], job[3], job[4]].append(job)
        rng = random.Random(args.seed)
        for group in groups.values():
            rng.shuffle(group)
        jobs = [r for group in groups.values() for r in group]
    return jobs


def observe(actors, stage, arm, n, width, block, repeats):
    exe = actors['split' if arm == 'split' else 'previous']
    mode = 'window' if arm == 'split' else arm
    argv = [str(exe), mode, str(n), str(width), str(repeats)]
    started_utc = time.time_ns()
    started = time.perf_counter_ns()
    with subprocess.Popen(argv, stdout=subprocess.PIPE, text=True) as child:
        stdout = child.communicate()[0]
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, argv)
    elapsed = time.perf_counter_ns() - started
    region, digest = map(int, stdout.split())
    if region <= 0 or digest != (component.expected(n, width) * repeats) & component.MASK:
        raise ValueError(f'wrong scan clock or document digest for {arm}/{n}/{width}/{repeats}')
    return dict(stage=stage, arm=arm, n=n, width=width, block=block, repeats=repeats,
                region_ns=region, digest=digest, pid=child.pid, process_ns=elapsed,
                start_utc_ns=started_utc, end_utc_ns=time.time_ns())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('subject', choices=('clock', 'symbols'))
    parser.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_DEFRADB_FIFO_SPLIT_CACHE', ROOT / '.research-cache/defradb-fifo-split')))
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--rust-repo', type=Path, help='checkout containing the pinned upstream Rust76 commit')
    parser.add_argument('--lean', default=os.environ.get('LEAN', 'lean'))
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang-18'))
    parser.add_argument('--cxx', default=os.environ.get('CXX', 'clang++-18'))
    parser.add_argument('--component-toolchain', type=Path, help='Rust 1.88.0 bin directory')
    parser.add_argument('--cargo-home', type=Path, default=os.environ.get('CARGO_HOME'))
    parser.add_argument('--offline', action='store_true', help='use the locally cached locked component dependencies')
    parser.add_argument('--jobs', type=int, default=4, help='Cargo build jobs')
    parser.add_argument('--previous-exe', '--exe', type=Path, help='prepared Rust/C++/previous typed-window component')
    parser.add_argument('--split-exe', type=Path, help='separately linked split typed-entry component')
    parser.add_argument('--previous-objects', type=Path)
    parser.add_argument('--split-objects', type=Path)
    parser.add_argument('--full', action='store_true', help='run the original checks, pilots, repetitions and 192-child measurement order')
    parser.add_argument('--calls', type=int, default=2, help='complete scans per bounded measured child')
    parser.add_argument('--blocks', type=int, default=4, help='balanced four-arm blocks per width in bounded mode')
    parser.add_argument('--width', type=int, choices=WIDTHS)
    parser.add_argument('--seed', type=int, help='shuffle participants within each original block for an independent order')
    parser.add_argument('--cpu', type=int, help='pin this Linux operator and its children to one eligible core')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--prepare-only', action='store_true')
    mode.add_argument('--check-only', action='store_true')
    mode.add_argument('--regrade', '--archived', action='store_true', help='read the original saved comparison or symbol sizes')
    parser.add_argument('--out', type=Path, help='retain the complete measured report')
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    args.repo = args.repo.resolve()
    if args.blocks < 1 or args.calls < 1:
        parser.error('--blocks and --calls must be positive')
    report = dict(subject=args.subject, core_source='f66f4ec8d5c1325eda33e58684c55662e6a238a7',
                  rust_source='76e33a06a85d4e5108a59f2aac92070df70e51de')
    source = history() if args.subject == 'clock' else []
    if args.regrade:
        report['source'] = 'original records'
        if args.subject == 'symbols':
            report['symbol_bytes'] = component.symbol_sizes()
        else:
            report['checks'] = len(json.loads(gzip.decompress((HERE / 'checks.json.gz').read_bytes())))
            report['pilots'] = sum(r['stage'] == 'pilot' for r in source)
            report['measured_children'] = sum(r['stage'] == 'full' for r in source)
            report['results'] = component.component(component.saved_component(True), ARMS)
    elif args.subject == 'symbols':
        if bool(args.previous_objects) != bool(args.split_objects):
            parser.error('supply both prepared object directories')
        dirs = dict(zip(ROLES, (args.previous_objects, args.split_objects))) if args.previous_objects else {
            role: prepare(args, role, component=False) for role in ROLES}
        report['source'] = 'supplied objects' if args.previous_objects else 'source-built objects'
        if not args.prepare_only:
            report['symbols'] = symbols(dirs)
    else:
        if bool(args.previous_exe) != bool(args.split_exe):
            parser.error('supply both complete component programs')
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        if args.previous_exe:
            actors = dict(zip(ROLES, (args.previous_exe.resolve(), args.split_exe.resolve())))
        else:
            if args.component_toolchain is None and any(not (args.cache / role / 'products/cursor-window-component').is_file() for role in ROLES):
                args.component_toolchain = rust_tools()
            actors = {role: prepare(args, role) for role in ROLES}
        report['source'] = 'supplied component programs' if args.previous_exe else 'source-built component programs'
        report['program_bytes'] = {role: p.stat().st_size for role, p in actors.items()}
        if not args.prepare_only:
            checks = json.loads(gzip.decompress((HERE / 'checks.json.gz').read_bytes()))
            if not args.full:
                checks = [r for r in checks if r[1] == r[2] or (r[1] == 0 and r[2] == 1)]
            if args.width is not None:
                checks = [r for r in checks if r[2] == args.width]
            report['checks'] = [observe(actors, 'check', a, n, w, 0, reps) for a, n, w, reps, digest in checks]
            if any(observed['digest'] != recorded[4] for observed, recorded in zip(report['checks'], checks)):
                raise ValueError('document digest differs from its original preflight')
            if not args.check_only:
                rows = [observe(actors, *job) for job in schedule(args, source)]
                report['children'] = rows
                scored = [r for r in rows if r['stage'] == 'full']
                report['pilots'] = len(rows) - len(scored)
                report['measured_children'] = len(scored)
                report['results'] = component.component(((r['arm'],r['n'],r['width'],r['block'],r['repeats'],
                                      f"{r['region_ns']} {r['digest']}") for r in scored), ARMS)
    result = json.dumps(report, indent=2) + '\n'
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(result)
    print(result, end='')


if __name__ == '__main__':
    main()
