"""Measure source-pinned checked arithmetic at its original instruction boundary."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))

from benchmarks.studies.core.checked_lanes import maps, policies, sobel
from benchmarks.studies.core.checked_lanes.products import Products, command

FP = 'core-ieee-map-lanes'
BYTE = 'core-checked-byte-lanes'
FAST = {
    FP: [f'22645/map-profiles/all/cost-clang-roots32-0-{v}' for v in ('pre','new','cpp','rust')],
    BYTE: [
        f'22863/profiles-frozen/clang-{operation}-{variant}'
        for operation in ('xor','sum')
        for variant in ('pre','new','cpp_'+operation,'rust_'+operation)
    ],
}


def history():
    with gzip.open(HERE / 'history.json.gz', 'rt') as stream:
        return json.load(stream)


def frozen_rows(study, rows):
    if study not in (FP, BYTE):
        return sobel.shipping(study, rows)
    selected = {}
    for row in rows:
        variant = row['variant']
        variants = ('before', 'after') if variant in ('pre', 'new') else (variant,)
        for role in variants:
            name = row['id'].rsplit('-', 1)[0] + '-' + role
            selected[name] = {**row, 'id': name, 'variant': role, 'historical_parent': row['id']}
    return list(selected.values())


def select_cases(rows, names):
    selected = [row for row in rows if row['id'] in names]
    absent = set(names) - {row['id'] for row in selected}
    if absent:
        raise ValueError('Unknown cases: ' + ', '.join(sorted(absent)))
    return selected


def selections(args):
    rows = [row for row in history() if row['study'] == args.study]
    if args.case:
        if args.shipping:
            shipped = frozen_rows(args.study, rows)
            if set(args.case) <= {row['id'] for row in shipped}:
                return select_cases(shipped, args.case)
        rows = select_cases(rows, args.case)
    elif not (args.full or args.all_cases or args.history or args.list_cases):
        names = FAST.get(args.study) or sobel.QUICK[args.study]
        rows = select_cases(rows, names)
    return frozen_rows(args.study, rows) if args.shipping else rows


def native_actor(args, products, row):
    if args.study == FP:
        return maps.ieee(products, row, args.full)
    if args.study == BYTE:
        return maps.byte_rows(products, row, 1080 if args.full else args.rows)
    return sobel.frame(products, row, 1078 if args.full else args.rows)


def observation(args, products, row, out):
    actor = native_actor(args, products, row)
    entry = dict(case=row['id'], source_role=actor.source_role, boundary=actor.boundary,
                 fresh_units=actor.units, historical_units=row['units'], historical_Ir=row['original_ir'],
                 historical_case=row.get('historical_parent', row['id']))
    if args.prepare_only:
        return {**entry, 'executable': str(actor.argv[0])}
    if args.check_only:
        return {**entry, 'witness': command(actor.argv).strip()}

    raw = out / (row['id'].replace('/', '--') + '.callgrind')
    start = time.perf_counter_ns()
    witness = command(['valgrind', '--quiet', '--tool=callgrind', '--instr-atstart=no',
                       '--callgrind-out-file=' + str(raw), *actor.argv]).strip()
    elapsed = time.perf_counter_ns() - start
    fields = dict(re.findall(r'^(events|totals):\s*(.*?)$', raw.read_text(), re.M))
    events = dict(zip(fields['events'].split(), map(int, fields['totals'].split())))
    return {**entry, 'guest_events': events, 'Ir_per_unit': events['Ir'] / actor.units,
            'guest_process_wall_ns': elapsed, 'witness': witness}


def prepared(args):
    overrides = {}
    if args.issuer_root:
        for directory in args.issuer_root.iterdir():
            core = directory / 'core'
            if (core / '.lake/build/bin/nativeC').is_file():
                overrides[directory.name] = core
    for role, core in [('before', args.before_core), ('after', args.core)]:
        if core:
            overrides[role] = core
    for value in args.issuer:
        role, core = value.split('=', 1)
        overrides[role] = Path(core)
    return Products(args.repo, args.cache, overrides, args.rustc, args.lake, args.ffmpeg_source, args.ffmpeg_build)


def run(args, out):
    rows = selections(args)
    if args.list_cases:
        return dict(study=args.study, cases=[row['id'] for row in rows])
    if args.history:
        return dict(study=args.study, observer='retained original marked Callgrind profiles', rows=rows)
    products = prepared(args)
    if args.policy_checks:
        if args.study == 'core-sobel-libm-policy':
            return policies.math_edges(args, products)
        if args.study == 'core-sobel-fma-dispatch':
            return policies.cpu_gates(args, products, out)
        raise ValueError('--policy-checks selects the strict libm or FMA dispatch study.')
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        measurements = list(pool.map(lambda row: observation(args, products, row, out), rows))
    return dict(study=args.study, profile='frozen issuers' if args.shipping else 'historical sources',
                workload='original extent' if args.full else 'bounded extent', measurements=measurements)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('study', choices=sorted({row['study'] for row in history()}))
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=ROOT / '.research-cache/checked-lanes')
    parser.add_argument('--issuer-root', type=Path, help='directory containing prepared ROLE/core trees')
    parser.add_argument('--issuer', action='append', default=[], metavar='ROLE=CORE')
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--core', type=Path)
    parser.add_argument('--rustc')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--ffmpeg-source', type=Path)
    parser.add_argument('--ffmpeg-build', type=Path)
    parser.add_argument('--case', action='append', help='case from --list-cases, repeat to select several')
    parser.add_argument('--shipping', action='store_true')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--all-cases', action='store_true')
    parser.add_argument('--rows', type=int, default=4)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--qemu', default='qemu-x86_64-static')
    parser.add_argument('--compiler-rt', type=Path, help='Clang resource directory containing compiler-rt builtins')
    group = parser.add_mutually_exclusive_group()
    for flag in ('history', 'list-cases', 'check-only', 'prepare-only', 'policy-checks'):
        group.add_argument('--' + flag, action='store_true')
    parser.add_argument('--report', type=Path)
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    if not 1 <= args.rows <= 1078:
        parser.error('--rows must be between 1 and 1078.')
    if args.history and args.shipping:
        parser.error('--history describes the original actors. Use --shipping for a fresh compiler comparison.')
    if args.artifacts:
        args.artifacts.mkdir(parents=True, exist_ok=True)
        result = run(args, args.artifacts)
    else:
        with TemporaryDirectory() as scratch:
            result = run(args, Path(scratch))
    rendered = json.dumps(result, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(rendered)
    else:
        sys.stdout.write(rendered)


if __name__ == '__main__':
    main()
