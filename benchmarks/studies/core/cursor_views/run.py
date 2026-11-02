#!/usr/bin/env python3
"""Measure complete vector cursor and drain calls across the original source controls."""
import argparse
from collections import defaultdict
import gzip
import itertools
import json
import os
from pathlib import Path
import runpy
import statistics
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.cursor_views import products

ORIGINAL = json.loads(gzip.decompress((HERE / 'original.json.gz').read_bytes()))
STUDIES = {'core-unread-cursor-state-clocks': 'state', 'core-unread-cursor-relative-bounds': 'window'}
ARMS = {'state': ('stock', 'single', 'field', 'rust', 'cpp'), 'window': ('stock', 'single', 'window'),
        'shipping': ('before', 'after', 'rust', 'cpp'),
        'vive-rust': ('first', 'rust'), 'vive-rust-cpp': ('fd05', 'rust', 'cpp')}
HISTORIES = ('vive-rust', 'vive-rust-cpp')
DEFAULT_CASE = {'state': ('cursor_word', 4096, 1, 'clock-first'), 'window': ('cursor_word', 65536, 2, 'clock-first'),
                'vive-rust': ('cursor_word', 4096, 5, 'clock-first'),
                'vive-rust-cpp': ('cursor_owner', 4096, 2, 'kernel-first')}
SEEDS = {'state': 349879, 'window': 205119, 'vive-rust': 349879, 'vive-rust-cpp': 349879}
COMPARISONS = {'state': [('single','stock'), ('single','field'), ('single','rust'), ('single','cpp'), ('field','stock')],
               'window': [('window','stock'), ('window','single'), ('single','stock')],
               'shipping': [('after','before'), ('after','rust'), ('after','cpp'), ('before','rust'), ('before','cpp')],
               'vive-rust': [('first','rust')], 'vive-rust-cpp': [('fd05','rust'), ('fd05','cpp')]}


def case_name(case):
    return '-'.join(map(str, case))


def rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def check(cases, actors, model):
    result = []
    for case in cases:
        kind, size, mode, layout = case
        expected = model(size, mode)[0]
        for arm, product in actors.items():
            output = products.command([product / (kind + '-' + layout), size, mode, 1])
            digest, _ = map(int, output.split())
            if digest != expected:
                raise ValueError((case, arm, digest, expected))
            result.append(dict(case=case_name(case), arm=arm, digest=digest))
    return result


def summaries(groups, samples, panel):
    cells = defaultdict(list)
    per_arm = defaultdict(list)
    for group in groups:
        values = {samples[pid]['arm']: samples[pid]['elapsed_ns'] / samples[pid]['repeats']
                  for pid in group['pids']}
        case = case_name(group['case'])
        for arm, elapsed in values.items():
            per_arm[case, arm].append(elapsed)
        for arm, reference in COMPARISONS[panel]:
            if arm in values and reference in values:
                cells[case, arm, reference].append(values[arm] / values[reference])
    result = []
    for (case, arm, reference), values in cells.items():
        quartiles = statistics.quantiles(values, n=4, method='inclusive') if len(values) > 1 else values * 3
        result.append(dict(case=case, arm=arm, reference=reference, groups=len(values),
                           q1=quartiles[0], median=statistics.median(values), q3=quartiles[2]))
    times = [dict(case=case, arm=arm, groups=len(values), median_ns_per_call=statistics.median(values))
             for (case, arm), values in per_arm.items()]
    return result, times


def run(args, out):
    family = args.historical_profile or STUDIES[args.study]
    registered = sorted(map(tuple, ORIGINAL[family]['cases']),
                        key=lambda c: (products.KINDS.index(c[0]), c[1], c[2], products.LAYOUTS.index(c[3])))
    by_name = {case_name(c): c for c in registered}
    if args.list_cases:
        return dict(study=args.study, cases=by_name)
    if args.grade_tape:
        from benchmarks.studies.core.cursor_views.history import grade
        return grade(args, family, out)
    if args.case:
        cases = [by_name[name] for name in args.case]
    else:
        cases = registered if args.full or args.all_cases else [DEFAULT_CASE[family]]
    panel = 'shipping' if args.shipping else family
    arms = ('stock', 'single') if args.placement else tuple(args.role or ARMS[panel])
    if 'rust' in arms and not args.rustc:
        args.rustc = products.command(['rustup', 'which', '--toolchain', '1.88.0', 'rustc']).strip()
    root = products.controls(args)
    model = products.model(root)
    if args.placement:
        from benchmarks.studies.core.cursor_views.placement import measure
        if not args.case and not args.full and not args.all_cases:
            cases = [('cursor_word', 65536, 3, 'clock-first')]
        return measure(args, root, model, cases, out)
    actors = {arm: products.build(args, root, arm) for arm in arms}
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    builds = {arm: json.loads((path / 'build.json').read_text()) for arm, path in actors.items()}
    result = dict(study=args.study, panel=panel, roles=arms, cpu=cpu, state_issuer=args.state_issuer,
                  products=builds, source_roles=products.PINS, original_children=ORIGINAL[family]['children'])
    if args.check_only:
        checks = (itertools.product(products.KINDS, (0, 7, 4096, 65536), range(7), products.LAYOUTS)
                  if args.full else cases)
        return {**result, 'checks': check(checks, actors, model)}
    if args.guest:
        from benchmarks.studies.core.cursor_views.counters import profile
        return {**result, 'guest': profile(cases, actors, model, out)}
    sampler = runpy.run_path(str(ROOT / 'core/bench/btree-into/sample_clear.py'))
    orders = sampler['balanced_orders'](arms) if args.full else [arms, tuple(reversed(arms))]
    if args.blocks:
        balanced = sampler['balanced_orders'](arms)
        orders = [balanced[i % len(balanced)] for i in range(args.blocks)]
    target = args.target_ms or (175 if args.full else 30)
    pilot = 45 if args.full else 4
    seed = args.seed if args.seed is not None else SEEDS[family]
    strict = args.require_quiet or args.full
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        stage = Path(tmp)
        for arm, product in actors.items():
            for kind, layout in itertools.product(products.KINDS, products.LAYOUTS):
                (stage / f'{kind}-{arm}-{layout}').symlink_to(product / f'{kind}-{layout}')
        try:
            sampler['measure'](stage, cpu, cases, lambda _kind, n, mode: model(n, mode)[0], target,
                               modes=dict.fromkeys(arms, 0), name=panel, seed=seed, orders=orders,
                               pilot_ms=pilot, require_quiet=strict, max_attempts=len(cases)*len(orders)*4)
        finally:
            for tape in stage.glob(panel + '-*.json*'):
                tape.replace(out / tape.name)
    observations = rows(out / (panel + '-samples.jsonl'))
    attempts = rows(out / (panel + '-groups.jsonl'))
    selected = [g for g in attempts if g['accepted'] or not strict]
    samples = {r['pid']: r for r in observations}
    ratios, times = summaries(selected, samples, panel)
    result.update(protocol=json.loads((out / (panel + '-protocol.json')).read_text()), pilot_ms=pilot,
                  children=len(observations), pilot_children=sum(r['phase']=='pilot' for r in observations),
                  attempted_groups=len(attempts), selected_groups=len(selected),
                  quiet_groups=sum(g['accepted'] for g in selected),
                  paired_ratios=ratios, per_arm=times)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('study', choices=STUDIES)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=ROOT/'.research-cache/cursor-views')
    parser.add_argument('--issuer-cache', type=Path)
    parser.add_argument('--controls', type=Path, help='share one pinned Rust, C++ and driver source path across caches')
    for role in ('first', 'stock', 'single', 'reviewed', 'before'):
        parser.add_argument('--' + role + '-core', type=Path)
    parser.add_argument('--core', dest='after_core', type=Path)
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--cxx', default='clang++-18')
    parser.add_argument('--rustc')
    parser.add_argument('--full', action='store_true', help='original 175 ms target and complete balanced orders')
    parser.add_argument('--all-cases', action='store_true', help='all original inputs at the bounded budget')
    issuers = parser.add_mutually_exclusive_group()
    issuers.add_argument('--historical-profile', choices=HISTORIES,
                         help='earlier 56-geometry comparison on the original e71f or fd05 issuer')
    issuers.add_argument('--placement', action='store_true', help='relink the historical and current state objects at four text offsets')
    issuers.add_argument('--shipping', action='store_true', help='compare pre/post unification, Clang++ and Rust')
    issuers.add_argument('--state-issuer', choices=('before', 'after'),
                         help='hold the compiler fixed across the three cursor-state source forms')
    observer = parser.add_mutually_exclusive_group()
    observer.add_argument('--grade-tape', type=Path,
                          help='regrade the retained .json.gz receipt or an original cursor tape directory')
    observer.add_argument('--check-only', action='store_true')
    observer.add_argument('--guest', action='store_true', help='count one complete exported call with Callgrind')
    parser.add_argument('--list-cases', action='store_true')
    parser.add_argument('--case', action='append')
    parser.add_argument('--role', action='append', choices=sorted({r for arms in ARMS.values() for r in arms}))
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--require-quiet', action='store_true', help='admit only groups with idle SMT and 98% child CPU/wall')
    parser.add_argument('--blocks', type=int)
    parser.add_argument('--target-ms', type=int)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--fresh', action='store_true')
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    if (args.state_issuer or args.placement or args.historical_profile) and STUDIES[args.study] != 'state':
        parser.error('source-issuer, text placement and historical profiles use the cursor-state study')
    if args.grade_tape and not args.historical_profile:
        parser.error('--grade-tape requires --historical-profile')
    if args.placement and args.guest:
        parser.error('use --guest on a selected source form to count its complete call')
    args.cache = args.cache.resolve()
    args.issuer_cache = args.issuer_cache or args.cache
    with tempfile.TemporaryDirectory(prefix='vive-cursor-views-') as scratch:
        result = run(args, (args.artifacts or Path(scratch)).resolve())
    text = json.dumps(result, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
