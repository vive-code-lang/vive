"""Time the original checked stable merge with two independent scalar limits."""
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
sys.path.insert(0, str(ROOT/'core/bench/optimizer'))
from bench import balanced_orders
from benchmarks.studies.core.merge_refusal.prepare import AFTER, BASE, BEFORE, OUTLINE, RELEASE, SOURCE, build
from benchmarks.studies.core.optimizer.observers import busy_ticks, marked_ir

HISTORICAL = ('baseline', 'outlined', 'inline', 'snapshot')
CURRENT = ('before', 'after', 'cpp', 'rust')
MODES = ('valid', 'short-source', 'early-refusal', 'short-destination', 'short-records')
CELLS = {f'{n}:{mode}': (n, i) for n in (32, 4096) for i, mode in enumerate(MODES)}


def command(binary, case, calls):
    n, mode = CELLS[case]
    return [str(binary), str(n), str(mode), str(calls)]


def check(binary, case):
    subprocess.check_output(command(binary, case, 1), text=True)
    n, mode = CELLS[case]
    return {'accepted': mode == 0, 'written_prefix': (n, n-2, 0, n//2, n-2)[mode],
            'verified_destination_words': n//2 if mode == 3 else n}


def profile(binary, case, path, valgrind):
    _, instructions = marked_ir(command(binary, case, 1), 'call_merge', path, valgrind)
    return instructions


def schedule(roles, cases, blocks, seed):
    rng = random.Random(seed)
    trial = 0
    while trial < blocks:
        orders = balanced_orders(roles)
        rng.shuffle(orders)
        for order in orders:
            if trial == blocks:
                return
            for case in rng.sample(cases, len(cases)):
                yield trial, case, order
            trial += 1


def clock(args, actors, roles, cases, blocks, divisor):
    rows = []
    for trial, case, order in schedule(roles, cases, blocks, args.seed):
        n, _ = CELLS[case]
        calls = max(1, (1024 if n == 32 else 32) // divisor)
        for attempt in range(8):
            start = busy_ticks(args.sibling)
            group = []
            for pos, role in enumerate(order):
                ns = int(subprocess.check_output(command(actors[role], case, calls), text=True))
                group.append(dict(trial=trial, case=case, position=pos, role=role, calls=calls,
                                  elapsed_ns=ns, attempt=attempt))
            ticks = busy_ticks(args.sibling) - start
            rows.extend(dict(**row, sibling_busy_ticks=ticks, accepted=ticks == 0) for row in group)
            if not ticks:
                break
        else:
            raise RuntimeError(f'{case} trial {trial} had a busy sibling in eight attempts')
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=ROOT)
    ap.add_argument('--cache', type=Path, default=Path(tempfile.gettempdir())/'vive-internal-merge')
    for name in ('baseline', 'outline', 'release', 'before'):
        ap.add_argument('--'+name+'-core', type=Path)
    ap.add_argument('--core', type=Path, help='prepared post-unification issuer')
    ap.add_argument('--verify-first-outline', action='store_true',
                    help='compare the full stable-sort export of the two original range issuers')
    select = ap.add_mutually_exclusive_group()
    select.add_argument('--compare-early', action='store_true',
                        help='compare the post-unification fallback with its first impossible source read discharged')
    select.add_argument('--role', action='append', choices=HISTORICAL+CURRENT)
    ap.add_argument('--case', action='append', choices=CELLS)
    ap.add_argument('--full', action='store_true', help='restore 24 trials, all ten cases and original call counts')
    ap.add_argument('--blocks', type=int)
    ap.add_argument('--round-divisor', type=int)
    ap.add_argument('--seed', type=int, default=999585)
    ap.add_argument('--check-only', action='store_true')
    ap.add_argument('--instructions', action='store_true', help='count Callgrind Ir inside one call_merge call')
    ap.add_argument('--profile-dir', type=Path)
    ap.add_argument('--cpu', type=int)
    ap.add_argument('--sibling', type=int)
    ap.add_argument('--cc', default='/usr/bin/clang' if Path('/usr/bin/clang').is_file() else 'clang')
    ap.add_argument('--cxx', default='/usr/bin/clang++' if Path('/usr/bin/clang++').is_file() else 'clang++')
    ap.add_argument('--rustc', default='rustc')
    ap.add_argument('--arch', default='x86-64-v3')
    ap.add_argument('--valgrind', default='valgrind')
    ap.add_argument('--report', type=Path)
    args = ap.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    groups = [('after', 'after-guarded')] if args.compare_early else (HISTORICAL, CURRENT)
    roles = args.role or [role for group in groups for role in group]
    cases = args.case or (list(CELLS) if args.full or args.check_only
                         else ['32:early-refusal', '4096:valid', '4096:short-source'])
    blocks = args.blocks if args.blocks is not None else 24 if args.full else 4
    divisor = args.round_divisor if args.round_divisor is not None else 1 if args.full else 8
    actors, sizes, equal = build(args, roles)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    checks = {role: {case: check(actors[role], case) for case in cases} for role in roles}
    rows, medians, counters = [], {}, {}
    if args.instructions:
        path = args.profile_dir or args.cache/'profiles'
        path.mkdir(parents=True, exist_ok=True)
        for role in roles:
            counters[role] = {case: profile(actors[role], case, path/f'{role}-{case}.callgrind', args.valgrind)
                              for case in cases}
    elif not args.check_only:
        for group in groups:
            selected = [role for role in group if role in roles]
            if selected:
                rows.extend(clock(args, actors, selected, cases, blocks, divisor))
        for case in cases:
            medians[case] = {role: statistics.median(row['elapsed_ns']/row['calls'] for row in rows
                if row['accepted'] and row['case']==case and row['role']==role) for role in roles}
    result = {'study': 'core-internal-merge-refusal', 'source': SOURCE, 'baseline': BASE,
              'first_outline': OUTLINE, 'released_outline': RELEASE, 'identical_outlined_C': equal,
              'before': BEFORE, 'after': AFTER, 'seed': args.seed, 'cpu': args.cpu, 'sibling': args.sibling,
              'c_target': args.arch, 'roles': roles, 'cases': cases, 'checked': checks,
              'object_symbols_bytes': sizes, 'median_ns_per_call': medians,
              'guest_instructions_per_call': counters, 'observations': rows}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps({'checked': len(cases)*len(roles), 'observations': len(rows),
                          'median_ns_per_call': medians, 'guest_instructions_per_call': counters}, indent=2))
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
