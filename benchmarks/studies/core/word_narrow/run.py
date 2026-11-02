"""Measure WordNarrow.select after parsing and checking, inside the native Lean actor."""
from pathlib import Path
import argparse
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.word_narrow.prepare import BASE, BEFORE, AFTER, products
from benchmarks.studies.core.optimizer.observers import busy_ticks, marked_ir


def observe(actor, case, rounds, expected, profile=None, valgrind=None):
    binary, programs = actor
    path, proc = programs[case]
    command = [binary, path, proc, str(rounds)]
    if profile:
        path, symbol = profile
        output, guest_ir = marked_ir(command, symbol, path, valgrind)
    else:
        output, guest_ir = subprocess.check_output(command, text=True), None
    values = list(map(int, output.split()))
    ns, score, count, instructions, locals_count = values
    if (score, count, instructions, locals_count) != (
            expected['selected'] * rounds, rounds, expected['instructions'], expected['locals']):
        raise ValueError(f'{binary.name} {case} produced {values} for {expected}')
    result = {'rounds': rounds, 'selected_slots': score // rounds,
              'instructions': instructions, 'locals': locals_count}
    if profile:
        result['guest_Ir'] = guest_ir
    else:
        result['elapsed_ns'] = ns
    return result


def group_clock(args, actors, cases, roles, shapes, blocks, divisor):
    rng = random.Random(args.seed)
    rows = []
    for trial in range(-1, blocks):
        for case in rng.sample(cases, len(cases)):
            rounds = max(1, shapes[case]['rounds'] // divisor)
            order = roles if trial % 2 else roles[::-1]
            for attempt in range(8):
                start = busy_ticks(args.sibling)
                pair = [dict(role=role, case=case, trial=trial, position=i, attempt=attempt,
                             **observe(actors[role], case, rounds, shapes[case])) for i, role in enumerate(order)]
                ticks = busy_ticks(args.sibling) - start
                rows.extend(dict(**row, sibling_busy_ticks=ticks, accepted=ticks == 0) for row in pair)
                if not ticks:
                    break
            else:
                raise RuntimeError(f'{case} trial {trial} had a busy sibling in eight attempts')
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=ROOT)
    ap.add_argument('--cache', type=Path, default=Path(tempfile.gettempdir())/'vive-word-narrow')
    ap.add_argument('--history-core', type=Path, help='optional read-only Lake build cache at the integer benchmark base')
    ap.add_argument('--before-core', type=Path)
    ap.add_argument('--core', type=Path)
    ap.add_argument('--lake', default='lake')
    select = ap.add_mutually_exclusive_group()
    select.add_argument('--compare-small', action='store_true',
                        help='compare post-unification with a checked rescan for up to 16 instructions')
    select.add_argument('--role', action='append', choices=('first', 'worklist', 'before', 'after'))
    shapes = json.loads((HERE/'cases.json').read_text())
    ap.add_argument('--case', action='append', choices=shapes)
    ap.add_argument('--full', action='store_true', help='all eight inputs with the original rounds and 16 pairs')
    ap.add_argument('--check-only', action='store_true')
    ap.add_argument('--instructions', action='store_true', help='count guest Ir in the native WordNarrow.plan called by the scoring actor')
    ap.add_argument('--profile-dir', type=Path)
    ap.add_argument('--valgrind', default='valgrind')
    ap.add_argument('--prepare-only', action='store_true')
    ap.add_argument('--blocks', type=int)
    ap.add_argument('--round-divisor', type=int)
    ap.add_argument('--seed', type=int, default=20261027)
    ap.add_argument('--cpu', type=int)
    ap.add_argument('--sibling', type=int)
    ap.add_argument('--report', type=Path)
    args = ap.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    cases = args.case or (list(shapes) if args.full or args.check_only else ['invalid-32', 'png'])
    groups = [('after', 'small-rescan')] if args.compare_small else [('first', 'worklist'), ('before', 'after')]
    roles = args.role or [role for group in groups for role in group]
    actors = products(args, roles, cases)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    blocks = args.blocks if args.blocks is not None else 16 if args.full else 3
    divisor = args.round_divisor if args.round_divisor is not None else 1 if args.full else 8
    rows, medians = [], {}
    if args.instructions:
        path = args.profile_dir or args.cache/'profiles'
        path.mkdir(parents=True, exist_ok=True)
        for case in cases:
            for role in roles:
                namespace = 'Core' if role in ('after', 'small-rescan') else 'Values'
                symbol = f'l___private_Vive_{namespace}_WordNarrow_0__Vive_{namespace}_WordNarrow_plan'
                mark = path/f'{role}-{case}.callgrind', symbol
                rows.append(dict(case=case, role=role, **observe(
                    actors[role], case, 1, shapes[case], mark, args.valgrind)))
    elif args.check_only:
        for case in cases:
            for role in roles:
                observed = observe(actors[role], case, 1, shapes[case])
                del observed['elapsed_ns']
                rows.append(dict(case=case, role=role, **observed))
    elif not args.prepare_only:
        for pair in groups:
            selected = [role for role in pair if role in roles]
            if selected:
                rows.extend(group_clock(args, actors, cases, selected, shapes, blocks, divisor))
        for case in cases:
            medians[case] = {role: statistics.median(r['elapsed_ns']/r['rounds'] for r in rows
                if r['case']==case and r['role']==role and r['trial']>=0 and r['accepted']) for role in roles}
    result = {'study': 'core-word-narrow-worklist', 'metric': 'native Lean monotonic nanoseconds per select',
              'base': BASE, 'before': BEFORE, 'after': AFTER, 'seed': args.seed, 'cpu': args.cpu,
              'sibling': args.sibling, 'check_only': args.check_only, 'marked_plan': args.instructions,
              'prepared': args.prepare_only,
              'cases': cases, 'roles': roles, 'median_ns_per_select': medians, 'observations': rows}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(result, indent=2) + '\n')
        print(json.dumps({'observations': len(rows), 'median_ns_per_select': medians}, indent=2))
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
