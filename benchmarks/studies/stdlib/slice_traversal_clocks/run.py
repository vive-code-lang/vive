"""Time the original position-only chunks and resident slice iterators."""
import argparse
from dataclasses import replace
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
from benchmarks.studies.core.owner_iterator_branches import products
from benchmarks.studies.stdlib.slice_traversal_clocks import functional, history, operators

STUDIES = {'stdlib-slice-chunk-position-clocks': operators.POSITIONS,
           'stdlib-slice-iterator-clocks': operators.ITERATORS}
LAYOUTS = ('clock-first', 'kernel-first')


def clocks(args, panel, cases, roles, images, expected, record, out):
    sampler = runpy.run_path(str(ROOT / 'core/bench/btree-into/sample_clear.py'))
    arms = tuple(roles)
    orders = sampler['balanced_orders'](arms) if args.full else [arms, tuple(reversed(arms))]
    if args.blocks:
        sequence = sampler['balanced_orders'](arms)
        orders = [sequence[i % len(sequence)] for i in range(args.blocks)]
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    seed = args.seed if args.seed is not None else record['tape']['protocol']['seed']
    target = args.target_ms or (175 if args.full else 12)
    strict = args.full or args.require_quiet
    with tempfile.TemporaryDirectory(dir=out) as temporary:
        stage = Path(temporary)
        for label, kind, layout in itertools.product(roles, {case[0] for case in cases}, LAYOUTS):
            (stage / f'{kind}-{label}-{layout}').symlink_to(images[roles[label], kind, layout])
        try:
            sampler['measure'](stage, cpu, cases, lambda _, n, m: expected(n, m), target,
                               modes=dict.fromkeys(roles, 0), seed=seed, name='query', orders=orders,
                               pilot_ms=45 if args.full else 4, per_arm_time=not args.full,
                               require_quiet=strict, max_attempts=len(cases) * len(orders) * 6)
        finally:
            for path in stage.glob('query-*.json*'):
                path.replace(out / path.name)
    tape = {name: list(map(json.loads, (out / f'query-{name}.jsonl').read_text().splitlines())) for name in ('groups', 'samples')}
    tape['protocol'] = json.loads((out / 'query-protocol.json').read_text())
    selected = [g for g in tape['groups'] if not strict or g['accepted']]
    ratios = []
    for case, values in history.rates(tape, selected).items():
        for arm, reference in itertools.combinations(roles, 2):
            scores = [row[arm] / row[reference] for row in values]
            ratios.append(dict(case=case, arm=arm, reference=reference, groups=len(values),
                               median=statistics.median(scores),
                               median_ns_per_query=statistics.median(row[arm] for row in values),
                               reference_ns_per_query=statistics.median(row[reference] for row in values)))
    return dict(protocol=tape['protocol'], children=len(tape['samples']), pilots=sum(r['phase']=='pilot' for r in tape['samples']),
                attempted_groups=len(tape['groups']), selected_groups=len(selected), quiet_groups=sum(g['accepted'] for g in selected),
                paired_ratios=ratios)


def run(args, out):
    panel = operators.OWNER_ORDER if args.owner_order else STUDIES[args.study]
    record = history.read()[panel.name]
    all_cases = [tuple(c) for c in record['tape']['protocol']['cases']]
    filters = (args.kind, args.records, args.mode, args.layout)
    if any(value is not None for value in filters):
        cases = [case for case in all_cases if all(value is None or value == actual for value, actual in zip(filters, case))]
    else:
        cases = all_cases if args.all_cases or args.full or args.functional else [panel.default]
    if not cases:
        raise SystemExit('No original geometry matches these filters.')
    if args.list_cases:
        return dict(study=args.study, panel=panel.name, cases=all_cases)
    expected, writer = operators.operator(args, panel)
    if args.history:
        return history.grade(panel, record, expected, writer, args.repo)
    roles = dict(operators.SHIPPING if args.shipping else panel.roles)
    if args.rustc is None:
        args.rustc = products.command(['rustup', 'which', '--toolchain', '1.88.0', 'rustc']).strip()
    versions = {name: products.command([tool, '--version']).splitlines()[0]
                for name, tool in [('clang', args.clang), ('clang++', args.clangxx), ('rustc', args.rustc)]}
    directory = (args.products or args.cache / 'products') / panel.name
    kinds = tuple(dict.fromkeys(c[0] for c in cases))
    images, workers = products.prepared(args, directory, roles.values(), kinds, versions, panel.source)
    controls = {}
    if args.singleton_controls:
        for control in ('singleton_equality', 'singleton_fold'):
            controlled = replace(panel.source, patch=HERE / (control + '.patch'))
            target = directory.parent / control
            actors, symbols = products.prepared(args, target, ['after'], kinds, versions, controlled)
            controls[control] = (replace(panel, source=controlled), actors, target)
            images.update({(control, kind, layout): image for (_, kind, layout), image in actors.items()})
            workers.update({control + '/' + key.partition('/')[2]: value for key, value in symbols.items()})
            roles[control] = control
    result = dict(study=args.study, panel=panel.name, roles=roles, measured_source=record['source'],
                  checked_source=panel.source.revision, workers=workers, tools=versions)
    if args.prepare_only:
        return {**result, 'products': len(images)}
    if args.functional:
        base_roles = {label: role for label, role in roles.items() if label not in controls}
        checks = functional.run(args, panel, cases, base_roles, images, expected, directory, out)
        for label, (variant, actors, target) in controls.items():
            extra = functional.run(args, variant, cases, {label: 'after'}, actors, expected, target, out / label)
            checks['linked_queries'] += extra['linked_queries']
            checks['reference_queries'] += extra['reference_queries']
            checks['zero_allocation_queries'].update(extra['zero_allocation_queries'])
        return {**result, **checks}
    if args.check_only or args.guest:
        rows = []
        for (kind, n, mode, layout), (label, role) in itertools.product(cases, roles.items()):
            count = 3 if args.guest else 1
            command = [images[role, kind, layout], n, mode, count]
            trace = out / f'{label}-{kind}-{n}-{mode}-{layout}.callgrind'
            if args.guest:
                command = ['valgrind', '--quiet', '--tool=callgrind', '--collect-atstart=no', '--toggle-collect=state_query',
                           '--cache-sim=yes', '--branch-sim=yes', '--callgrind-out-file=' + str(trace), *command]
            value = int(products.command(command).split()[0])
            if value != expected(n, mode) * count % (1 << 64):
                raise ValueError((label, kind, n, mode, value))
            row = dict(case=(kind,n,mode,layout), role=label, calls=count, digest=value)
            if args.guest:
                fields = {line.split(':',1)[0]:line.split()[1:] for line in trace.read_text().splitlines()
                          if line.startswith(('events:', 'totals:'))}
                row['events'] = dict(zip(fields['events'], map(int, fields['totals'])))
            rows.append(row)
        return {**result, 'observations': rows}
    return {**result, **clocks(args, panel, cases, roles, images, expected, record, out)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('study', choices=STUDIES)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=ROOT / '.research-cache/slice-traversal-clocks')
    parser.add_argument('--products', type=Path, help='parent directory of the prepared per-panel actors')
    parser.add_argument('--issuer-cache', type=Path)
    parser.add_argument('--original-core', type=Path)
    parser.add_argument('--candidate-core', type=Path)
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--core', type=Path)
    parser.add_argument('--clang', default='clang-18')
    parser.add_argument('--clangxx', default='clang++-18')
    parser.add_argument('--rustc')
    parser.add_argument('--owner-order', action='store_true', help='select the four-role resident-owner comparison')
    parser.add_argument('--shipping', action='store_true', help='compare both unification issuers, Clang++ and Rust')
    parser.add_argument('--singleton-controls', action='store_true',
                        help='also time the post-unification singleton equality and width-one fold source substitutions')
    parser.add_argument('--all-cases', action='store_true', help='all original geometries at the short budget')
    parser.add_argument('--full', action='store_true', help='original 175 ms shared repeat count and complete balanced orders')
    group = parser.add_mutually_exclusive_group()
    for name in ('history','check-only','functional','guest','prepare-only','list-cases'):
        group.add_argument('--' + name, action='store_true')
    parser.add_argument('--kind')
    parser.add_argument('--records', type=int)
    parser.add_argument('--mode', type=int)
    parser.add_argument('--layout', choices=LAYOUTS)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--blocks', type=int)
    parser.add_argument('--target-ms', type=int)
    parser.add_argument('--require-quiet', action='store_true')
    parser.add_argument('--fresh', action='store_true')
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    if args.owner_order and STUDIES[args.study] is operators.POSITIONS:
        parser.error('--owner-order uses the resident iterator study')
    if args.singleton_controls and (not args.shipping or STUDIES[args.study] is not operators.POSITIONS):
        parser.error('--singleton-controls uses the shipping position-only chunk study')
    args.cache = args.cache.resolve()
    args.issuer_cache = args.issuer_cache or args.cache
    with tempfile.TemporaryDirectory(prefix='vive-slice-traversal-') as temporary:
        out = (args.artifacts or Path(temporary)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        report = run(args, out)
    encoded = json.dumps(report, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(encoded)
    else:
        print(encoded, end='')


if __name__ == '__main__':
    main()
