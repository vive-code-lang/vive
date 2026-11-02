"""Measure the original prepared ASCII edit/copy and UTF-16 decode operations."""
import argparse
from collections import defaultdict, deque
from itertools import permutations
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
from benchmarks.studies.stdlib.child_clock import busy, child_cpu
from benchmarks.studies.stdlib.text.history.prepare import options
from benchmarks.studies.stdlib.text.source_clocks.prepare import build


def regrade(panel):
    children = {(r['pid'], r['start_utc_ns']): r for r in panel['subjects']}
    groups = defaultdict(list)
    for group in panel['groups']:
        samples = [children[tuple(key)] for key in group['processes']]
        rows = {sample['arm']: sample for sample in samples}
        good = all(r['cpu_wall'] >= .98 and r['timed_cpu_wall'] >= .98 and not r['sibling_ticks']
                   for r in rows.values())
        if good != group['accepted']:
            raise ValueError(group)
        if good:
            groups[tuple(group['case'])].append(rows)
    fields = 0
    for original in panel['paired']:
        key = tuple(original[k] for k in ('kind', 'case', 'layout'))
        samples = groups[key]
        calculated = {'blocks': len(samples), 'calls_per_child': samples[0]['selected']['repeats']}
        for arm in ('original', 'selected', 'rust'):
            calculated[arm + '_median_ns'] = round(median(s[arm]['elapsed_ns'] / s[arm]['repeats'] for s in samples), 2)
        for arm in ('original', 'rust'):
            values = [s['selected']['elapsed_ns'] / s[arm]['elapsed_ns'] for s in samples]
            for label, q in zip(('q25', 'median', 'q75'), quantiles(values, n=4, method='inclusive'), strict=True):
                calculated['selected_over_' + arm + '_' + label] = q
        for key, value in calculated.items():
            if float(original[key]) != value:
                raise ValueError((original, key, value))
            fields += 1
    return {'children': len(children), 'attempted_groups': len(panel['groups']),
            'admitted_groups': sum(map(len, groups.values())), 'table_cells': len(groups), 'checked_fields': fields}


def observe(args, executable, case, repeats, n):
    argv = [str(executable), str(n), str(case['shape']), str(case['method']), str(repeats), str(case['expected'])]
    ticks, cpu, utc, start = busy(args.sibling), child_cpu(), time.time_ns(), time.monotonic_ns()
    with subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                          env=dict(os.environ, LD_BIND_NOW='1')) as child:
        output, errors = child.communicate()
    wall, used, end_ticks = time.monotonic_ns() - start, round((child_cpu() - cpu) * 1e9), busy(args.sibling)
    if child.returncode or errors:
        raise RuntimeError((argv, child.returncode, errors))
    count, digest, elapsed, region_cpu = map(int, output.split())
    if count != repeats or digest != case['expected'] or min(elapsed, region_cpu) <= 0:
        raise ValueError((argv, output))
    return {'pid': child.pid, 'argv': argv, 'start_utc_ns': utc, 'repeats': count, 'digest': digest,
            'elapsed_ns': elapsed, 'region_cpu_ns': region_cpu, 'whole_wall_ns': wall,
            'cpu_wall': used / wall, 'timed_cpu_wall': region_cpu / elapsed,
            'sibling_ticks': end_ticks - ticks if ticks is not None else 0}


def run(args, panel):
    roles = ('original', 'selected', 'rust') if args.comparison == 'historical' else ('before', 'after', 'cpp', 'rust')
    programs = {role: build(args, args.family, panel, role) for role in roles}
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    cases = panel['cases'] if args.all else panel['cases'][:1]
    layouts = ('first', 'padded') if args.all else ('first',)
    pilots, geometries = [], {}
    fixed = {(r['case'], r['layout']): int(r['calls_per_child']) for r in panel['paired']}
    for case in cases:
        for layout in layouts:
            observations = [dict(role=role, case=case['name'], layout=layout,
                                 **observe(args, programs[role][layout], case, 1, panel['n'])) for role in roles]
            pilots.extend(observations)
            per_child = fixed[case['name'], layout] if args.original_order else max(1, math.ceil(
                args.target_ms * 1e6 / min(r['elapsed_ns'] for r in observations)))
            geometries[case['name'], layout] = case, per_child
    if args.check_only:
        return {'pilots': pilots, 'attempts': [], 'accepted_groups': 0}
    if args.original_order:
        jobs = [(tuple(g['case'][1:]), g['order']) for g in panel['groups']
                if g['accepted'] and tuple(g['case'][1:]) in geometries]
    else:
        orders = list(permutations(roles)) if len(roles) == 3 else [roles[i:] + roles[:i] for i in range(len(roles))]
        jobs = [(key, orders[i % len(orders)]) for key in geometries for i in range(args.blocks)]
        random.Random(args.seed).shuffle(jobs)
    pending = deque((key, order, 0) for key, order in jobs)
    attempts = []
    while pending:
        key, order, count = pending.popleft()
        case, repeats = geometries[key]
        rows = {role: observe(args, programs[role][key[1]], case, repeats, panel['n']) for role in order}
        good = all(r['cpu_wall'] >= args.min_cpu_wall and r['timed_cpu_wall'] >= args.min_cpu_wall
                   and not r['sibling_ticks'] for r in rows.values())
        attempts.append({'case': key, 'order': order, 'accepted': good, 'arms': rows})
        if not good:
            if count + 1 >= args.max_attempts:
                raise RuntimeError(f'{key}: {args.max_attempts} refused groups, last samples {rows}')
            pending.append((key, order, count + 1))
    return {'pilots': pilots, 'attempts': attempts, 'accepted_groups': len(jobs)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=('ascii', 'utf16'))
    options(parser)
    parser.add_argument('--products', type=Path, help='directory for the linked first/padded clock executables')
    parser.add_argument('--comparison', choices=('historical', 'matched'), default='historical')
    parser.add_argument('--prepared', type=Path, default=ROOT / '.research-cache/benchmarks/prepared')
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--history', action='store_true')
    parser.add_argument('--original-order', action='store_true', help='use the saved historical repetitions and six orders')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--sibling', type=int)
    parser.add_argument('--blocks', type=int, default=2)
    parser.add_argument('--target-ms', type=float, default=4)
    parser.add_argument('--min-cpu-wall', type=float)
    parser.add_argument('--max-attempts', type=int, default=32)
    parser.add_argument('--seed', type=int, default=731923)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    if args.original_order and args.comparison != 'historical':
        parser.error('--original-order selects the historical three-arm schedule')
    if args.min_cpu_wall is None:
        args.min_cpu_wall = .98 if args.original_order else .90
    with lzma.open(HERE / 'original.json.xz', 'rt') as source:
        panel = json.load(source)[args.family]
    started = time.monotonic()
    report = {'family': args.family, 'comparison': args.comparison, 'historical': regrade(panel)}
    if not args.history:
        report.update(run(args, panel))
    report['seconds'] = time.monotonic() - started
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + '\n')
    print(f"{args.family}: {report['historical']['children']} archived children, "
          f"{len(report.get('pilots', []))} fresh complete digests, {report.get('accepted_groups', 0)} admitted groups")


if __name__ == '__main__':
    main()
