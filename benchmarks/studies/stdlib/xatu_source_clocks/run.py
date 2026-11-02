"""Replay the original paired operation clocks on fresh strings or prepared word rings."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.stdlib.xatu_source_clocks.prepare import CACHE, HERE, RECORDS, ROLES
from benchmarks.studies.stdlib import paired_clock

REPRESENTATIVE = {'search': 'find-late-65536-2', 'split': 'split-0-periodic-hit-8192-1', 'drain': 'near-front'}
CANDIDATE = {'search': 'original', 'split': 'boundary', 'drain': 'dense'}


def grade(family):
    original = RECORDS[family]
    column = CANDIDATE[family] + '_ns'
    original = original | {'table': [r | {'vive_ns': r[column]} for r in original['table']]}
    if family != 'split':
        return paired_clock.validate(family, original)
    return original, {'cells': len(original['table']), 'attempted_pairs': original['archived_attempts'],
                      'accepted_pairs': sum(int(r['pairs']) for r in original['table']),
                      'original_child_records': original['original_child_records']}


def unified(original, family):
    aliases = {'packed': 'previous', 'rust': 'rust', 'cpp': 'cpp'} if family == 'search' else {
        'fixed': 'previous', 'buffered': 'cpp', 'rust': 'rust'}
    config = original['config'] | {'baselines': [aliases[r] for r in original['config']['baselines']]}
    table = [r | {'other': aliases[r['other']]} for r in original['table']]
    pairs = [[[aliases[case[0]], *case[1:]], block, order, accepted, indexes]
             for case, block, order, accepted, indexes in original.get('pairs', [])]
    return original | {'config': config, 'table': table, 'pairs': pairs}


def original_split_plan(original, modes, divisor):
    config = original['config']
    rows = {(r['other'], r['operation'], r['layout']): int(r['calls_per_child']) for r in original['table']}
    cases = [(other, n, i, layout) for other in config['baselines'] for i, n in enumerate(config['case_sizes'])
             for layout in config['layouts']]
    orders = [('vive', 'other'), ('other', 'vive')] * 4
    jobs = [(case, block, order, max(1, rows[case[0], config['labels'][case[2]], case[3]] // divisor))
            for case in cases for block, order in enumerate(orders)]
    random.Random(config['seed']).shuffle(jobs)
    return [j for j in jobs if j[0][2] in modes]


def executable(args, role, layout):
    if args.archived_products:
        original = CANDIDATE[args.family] if role == 'candidate' else role
        return (args.archived_products / (original + '-' + layout) if args.family == 'search'
                else args.archived_products / ('clang' if original == 'cpp' else original) / layout)
    return args.cache / 'actors' / args.family / role / layout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=ROLES)
    parser.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_XATU_SOURCE_CLOCKS_CACHE', CACHE)))
    parser.add_argument('--comparison', choices=('historical', 'unification'), default='historical')
    parser.add_argument('--input', action='append', help='select a named operation')
    parser.add_argument('--all', action='store_true', help='include every original operation')
    parser.add_argument('--original-order', action='store_true', help='use original pair orders and calls per child')
    parser.add_argument('--archived-batches', action='store_true', help='reuse original batch sizes with new balanced orders')
    parser.add_argument('--batch-divisor', type=int, default=1)
    parser.add_argument('--blocks', type=int, default=4)
    parser.add_argument('--calls', type=int, default=4)
    parser.add_argument('--seed', type=int, default=902941)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--sibling', type=int)
    parser.add_argument('--min-cpu-wall', type=float, default=0)
    parser.add_argument('--check-only', action='store_true', help='check complete results without a paired clock cohort')
    parser.add_argument('--regrade-only', action='store_true', help='read the original observations without building actors')
    parser.add_argument('--archived-products', type=Path, help='original search or drain ELF product directory')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if min(args.batch_divisor, args.calls, args.blocks) <= 0:
        parser.error('batch divisor, calls and blocks must be positive')
    if args.archived_products and (args.comparison != 'historical' or args.family == 'split'):
        parser.error('the recovered search and drain archives supply original ELF products')
    if args.comparison == 'unification' and args.family == 'drain':
        parser.error('the original drain receipt retained emitted C. Its source-issued pre/post comparison is unavailable')
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    original, archived = grade(args.family)
    if args.comparison == 'unification':
        original = unified(original, args.family)
    config = original['config']
    names = args.input or (config['labels'] if args.all else [REPRESENTATIVE[args.family]])
    if any(n not in config['labels'] for n in names):
        parser.error('choose an original input from ' + ', '.join(config['labels']))
    modes = [config['labels'].index(name) for name in names]
    roles = ROLES[args.family] if args.comparison == 'historical' else ('before', 'after', 'rust', 'cpp')
    report = {'family': args.family, 'comparison': args.comparison, 'archived': archived, 'operations': names,
              'clock_region': config['region'], 'default_candidate': CANDIDATE[args.family], 'roles': list(roles),
              'host': platform.platform(), 'physical_cpu': args.cpu, 'sibling': args.sibling,
              'seed': config['seed'] if args.original_order else args.seed, 'batch_divisor': args.batch_divisor,
              'original_order': args.original_order, 'archived_batches': args.archived_batches, 'blocks': args.blocks,
              'fixed_calls': args.calls, 'minimum_child_cpu_wall': args.min_cpu_wall, 'idle_sibling_required': args.sibling is not None}
    if not args.regrade_only:
        if not args.archived_products and any(not executable(args, r, 'clock-first').is_file() for r in roles):
            subprocess.run([sys.executable, HERE / 'prepare.py', args.family, '--cache', args.cache,
                            '--comparison', args.comparison], check=True)
        if args.check_only:
            checks = []
            for role in roles:
                for layout in config['layouts']:
                    exe = executable(args, role, layout)
                    for i in modes:
                        result = subprocess.check_output([exe, *map(str, config['case_args'][i]), '1'], text=True)
                        digest, elapsed = map(int, result.split())
                        if digest != original['digests'][str(i)] or elapsed <= 0:
                            raise ValueError(f'{exe} {config["labels"][i]} changed its complete result')
                        checks.append({'role': role, 'layout': layout, 'operation': config['labels'][i], 'digest': digest})
            report['checks'] = checks
        else:
            jobs = None
            if args.family == 'split' and args.original_order:
                jobs = original_split_plan(original, modes, args.batch_divisor)
                report['schedule'] = 'The original seed, eight planned orders and twelve recorded batch sizes. Original retries were lost.'
            groups, paired = paired_clock.execute(args, original, modes, executable, jobs=jobs)
            for row in paired:
                matches = [g for g in groups if g['accepted'] and (g['input'], g['layout'], g['other']) ==
                           (row['input'], row['layout'], row['other'])]
                for name in matches[0]['subjects']:
                    row[name + '_median_ns_per_call'] = median(g['subjects'][name]['region_ns'] / g['subjects'][name]['calls'] for g in matches)
            report.update(groups=groups, paired=paired)
        report['qualified'] = True
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ('groups', 'checks')}, indent=2))


if __name__ == '__main__':
    main()
