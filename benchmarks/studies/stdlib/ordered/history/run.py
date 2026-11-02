"""Replay the original ordered-set size-hint, clear/refill and replacement clocks."""
import argparse
from collections import defaultdict
import json
import lzma
import math
import os
from pathlib import Path
import random
from statistics import median, quantiles
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.child_clock import MASK, observe
from benchmarks.studies.stdlib.ordered.history.prepare import ISSUERS, SUBJECTS, build

FAMILIES = {'hints': ('hints',), 'clear': ('retain-clear', 'release-clear', 'integrated-clear'),
            'replace': ('replace', 'integrated-replace')}
QUICK = {'scan': 12, 'query': 29, 'map_clear': 5, 'set_clear': 1, 'replace': 1}


def history(stage):
    cells = defaultdict(lambda: defaultdict(list))
    children = stage['children']
    for case, arm, _, _, calls, _, digest, elapsed, _, _, _, cpu in children:
        if cpu != stage['cpu'] or elapsed <= 0 or digest != stage['cases'][case]['witness'] * calls & MASK:
            raise ValueError(f'original child result changed in {stage["tape"]} at case {case}, arm {arm}')
    for case, block, _, accepted, subjects in stage['groups']:
        rows = [children[i] for i in subjects]
        if any(r[0] != case or r[3] != block for r in rows):
            raise ValueError(f'original child belongs to a different case or block in {stage["tape"]}')
        admitted = all(r[9] >= .98 and r[10] == 0 for r in rows)
        if admitted != accepted:
            raise ValueError(f'original clock admission disagrees in {stage["tape"]}, block {block}')
        if admitted:
            for row in rows:
                cells[case][stage['actors'][row[1]]].append(row[7] / row[4])
    for i, numerator, denominator, groups, q25, middle, q75, num_ns, den_ns in stage['paired_table']:
        a, b = cells[i][numerator], cells[i][denominator]
        ratios = [x / y for x, y in zip(a, b, strict=True)]
        quartiles = [round(q, 5) for q in quantiles(ratios, n=4, method='inclusive')]
        if (len(ratios), quartiles, round(median(a)), round(median(b))) != (groups, [q25, middle, q75], num_ns, den_ns):
            raise ValueError(f'paired table disagrees with its admitted processes in {stage["tape"]}, case {i}')
    return {'children': len(children), 'groups': len(stage['groups']), 'paired_table_rows': len(stage['paired_table']),
            'accepted_groups': sum(g[3] for g in stage['groups']), 'geometries': len(stage['cases']),
            'median_ns': {i: {role: median(values) for role, values in arms.items()} for i, arms in cells.items()}}


def roles(stage, case, comparison):
    entries = {}
    if comparison in ('historical', 'both'):
        for role, info in case['roles'].items():
            provider = 'rust' if role.startswith('rust') else 'historical'
            subject = ('original' if provider == 'rust' else role) if stage == 'hints' else stage
            entries[role] = (subject, provider, info['mode'])
    if comparison in ('matched', 'both'):
        subject = 'outer' if stage == 'hints' else stage
        variants = {'': case['mode']} if stage == 'hints' else {
            role.removeprefix('vive-'): info['mode'] for role, info in case['roles'].items() if role.startswith('vive-')}
        for variant, mode in variants.items():
            suffix = '-' + variant if variant else ''
            for provider in ('before', 'after', 'rust', 'cpp'):
                # The public C++ and Rust containers offer clear and reconstruction. Only Vive exposes reuse here.
                if variant == 'reuse' and provider in ('rust', 'cpp'):
                    continue
                library = 'original' if stage == 'hints' and provider == 'rust' else subject
                entries[provider + suffix] = (library, provider, mode)
    return entries


def owner_result(program, case, mode):
    proc = subprocess.run([program / 'owners', str(case['n']), str(mode), '1'], capture_output=True, check=True)
    digest, elapsed = map(int, proc.stdout.split())
    starts, calloc, initial_resize, frees, resizes, size16 = map(int, proc.stderr.split())
    if digest != case['witness'] or elapsed <= 0 or starts + calloc + initial_resize != frees:
        raise RuntimeError((program, case, mode, proc.stdout, proc.stderr))
    if case['kind'].endswith('_clear'):
        n, shape = case['n'], mode % 8
        rounds = (0, 1, 1, 4, 2, 4)[shape]
        refill = 0 if shape == 1 else n // 16 if shape == 5 else n
        payloads = n + (len(range(1, n, 6)) if shape == 4 else 0) + rounds * refill
        expected = payloads if case['kind'] == 'map_clear' else 0
        if size16 != expected:
            raise RuntimeError(f'{program}: expected {expected} owned two-word payloads, observed {size16}')
    return {'digest': digest, 'allocations': starts + calloc + initial_resize, 'frees': frees,
            'resizes': resizes, 'sixteen_byte_allocations': size16}


def rotation(names, number):
    offset = number // 2 % len(names)
    order = names[offset:] + names[:offset]
    return order[::-1] if number % 2 else order


def run_stage(args, name, stage):
    selected = [i for i, c in enumerate(stage['cases'])
                if args.all or name.startswith('integrated-') or (c['n'] == 4096 and QUICK[c['kind']] == c['mode'])]
    specs = {i: roles(name, stage['cases'][i], args.comparison) for i in selected}
    programs, owners, measurements = {}, {}, []
    for i in selected:
        case = stage['cases'][i]
        for role, (source, provider, mode) in specs[i].items():
            key = source, provider, case['kind']
            if key not in programs:
                programs[key] = build(args, *key)
            owner_key = *key, case['n'], mode
            if owner_key not in owners:
                owners[owner_key] = owner_result(programs[key], case, mode)
    rows = []
    for i in selected:
        c = stage['cases'][i]
        rows.append({'original_case': i, 'kind': c['kind'], 'n': c['n'], 'mode': c['mode'], 'layout': c['layout'],
                     'witness': c['witness'], 'arms': {a: {'source': SUBJECTS[s].revision,
                        'issuer': ISSUERS[SUBJECTS[s].compiler if p == 'historical' else p] if p not in ('rust', 'cpp') else p,
                        'argument_mode': m, 'owners': owners[(s, p, c['kind'], c['n'], m)]} for a, (s, p, m) in specs[i].items()}})
    if args.check_only:
        for i, row in zip(selected, rows):
            c = stage['cases'][i]
            for role, (source, provider, mode) in specs[i].items():
                exe = programs[source, provider, c['kind']] / c['layout']
                row['arms'][role]['release_witness'] = observe(args, exe, (c['n'], mode), 1, c['witness'])['digest_sum']
        return {'cases': rows, 'owner_checks': len(owners), 'samples': []}
    build_affinity = os.sched_getaffinity(0)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    by_case = dict(zip(selected, rows))
    def child(i, role, calls):
        c = stage['cases'][i]
        src, prov, mode = specs[i][role]
        executable = programs[src, prov, c['kind']] / c['layout']
        return observe(args, executable, (c['n'], mode), calls, c['witness'])
    if args.original_order:
        jobs = [(i, block, [stage['actors'][stage['children'][j][1]] for j in subjects],
                 max(1, stage['children'][subjects[0]][4] // args.batch_divisor))
                for i, block, _, accepted, subjects in stage['groups'] if i in by_case and accepted]
    else:
        jobs = []
        rng = random.Random(args.seed)
        for i in selected:
            names = list(specs[i])
            rng.shuffle(names)
            fastest = min(child(i, role, 1)['region_ns'] for role in names)
            calls = max(1, math.ceil(args.target_ms * 1e6 / fastest))
            jobs.extend((i, block, rotation(names, block), calls) for block in range(args.blocks))
        rng.shuffle(jobs)
    accepted = defaultdict(lambda: defaultdict(list))
    for i, block, order, calls in jobs:
        for attempt in range(1, args.max_attempts + 1):
            readings = {role: child(i, role, calls) for role in order}
            ok = all(r['cpu_wall'] >= args.min_cpu_wall and not r['sibling_ticks'] for r in readings.values())
            measurements.append({'case': i, 'block': block, 'attempt': attempt, 'order': order, 'accepted': ok, 'arms': readings})
            if ok:
                for role, r in readings.items():
                    accepted[i][role].append(r['region_ns'] / r['calls'])
                break
        else:
            last = {role: (round(row['cpu_wall'], 3), row['sibling_ticks']) for role, row in readings.items()}
            raise RuntimeError(f'{name} case {i} block {block}: {args.max_attempts} rejected groups of {calls} calls. '
                               f'Last CPU/wall and sibling ticks: {last}. Use a longer child interval or a quiet physical core.')
    for i, row in by_case.items():
        for role, samples in accepted[i].items():
            row['arms'][role]['median_ns'] = median(samples)
    os.sched_setaffinity(0, build_affinity)
    return {'cases': rows, 'owner_checks': len(owners), 'accepted_groups': len(jobs), 'samples': measurements}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=FAMILIES)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=ROOT / '.research-cache/benchmarks/ordered-history')
    parser.add_argument('--history', action='store_true', help='Regrade the complete original process tapes')
    parser.add_argument('--all', action='store_true', help='Use all original 4,096 and 65,536-element layouts')
    parser.add_argument('--check-only', action='store_true', help='Check complete owner and value results without elapsed sampling')
    parser.add_argument('--comparison', choices=('historical', 'matched', 'both'), default='historical')
    parser.add_argument('--original-order', action='store_true', help='Reuse the admitted original groups, arm orders and repetitions')
    parser.add_argument('--batch-divisor', type=int, default=1)
    parser.add_argument('--blocks', type=int, default=2)
    parser.add_argument('--max-attempts', type=int, default=32, help='report the last CPU/SMT evidence if a group stays inadmissible')
    parser.add_argument('--target-ms', type=float, default=4)
    parser.add_argument('--min-cpu-wall', type=float)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--sibling', type=int)
    parser.add_argument('--seed', type=int, default=17)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--cxx', default='clang++-18')
    parser.add_argument('--rustc', default=os.environ.get('RUSTC'))
    parser.add_argument('--sdk', action='append', default=[], metavar='ROLE=CORE_DIR', help='Use an already-built matching compiler')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.original_order and args.comparison != 'historical':
        parser.error('--original-order uses the original historical arm set')
    if args.original_order and (args.cpu is None or args.sibling is None):
        parser.error('--original-order requires the measured CPU and its sibling for original admission')
    if args.min_cpu_wall is None:
        args.min_cpu_wall = .98 if args.original_order else .90
    args.sdk = {name: Path(path) for name, path in (value.split('=', 1) for value in args.sdk)}
    start = time.perf_counter()
    with lzma.open(HERE / 'original.json.xz', 'rt') as f:
        stages = json.load(f)['stages']
    if args.history:
        results = {name: history(stages[name]) for name in FAMILIES[args.family]}
    else:
        if args.rustc is None:
            args.rustc = subprocess.check_output(['rustup', 'which', '--toolchain', '1.88.0', 'rustc'], text=True).strip()
        results = {name: run_stage(args, name, stages[name]) for name in FAMILIES[args.family]}
    report = {'family': args.family, 'comparison': args.comparison, 'history': args.history,
              'all': args.all, 'check_only': args.check_only, 'cpu': args.cpu, 'sibling': args.sibling,
              'min_cpu_wall': args.min_cpu_wall, 'target_ms': args.target_ms, 'blocks': args.blocks,
              'seed': args.seed, 'seconds': time.perf_counter() - start, 'stages': results}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, separators=(',', ':')) + '\n')
    for name, r in results.items():
        if args.history:
            print(f"{name}: {r['children']} original children, {r['accepted_groups']}/{r['groups']} admitted groups, {r['geometries']} geometries, {r['paired_table_rows']} published paired rows")
        else:
            cells = sum(len(row['arms']) for row in r['cases'])
            print(f"{name}: {cells} role/layout results, {r['owner_checks']} complete owner checks, {r.get('accepted_groups', 0)} admitted groups")
    print(f"Elapsed {report['seconds']:.3f} s")


if __name__ == '__main__':
    main()
