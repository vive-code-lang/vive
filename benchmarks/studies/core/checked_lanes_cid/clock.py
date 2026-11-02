"""Time registered parent-block CID generation on the original 334-byte DAG-CBOR document."""
import argparse
from collections import deque
from itertools import permutations
import json
import lzma
import math
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.checked_lanes_cid.prepare import build, options, resolve, source
from benchmarks.studies.stdlib.child_clock import child_cpu, cpu_ticks

CID = 'bafyreif4yfkwyuo56dpvnp22y2sx73yrkih2pczacbkbqm6hkchkzaklxq'
ARMS = ('reference', 'held', 'null', 'new')
RATIOS = (('new', 'held'), ('new', 'reference'), ('held', 'reference'), ('held', 'null'))


def distribution(values):
    x = sorted(values)
    n = len(x)
    k = max(k for k in range(n // 2 + 1) if 2 * sum(math.comb(n, i) for i in range(k)) / 2 ** n <= .05)
    return {'median': median(x), 'rank_interval': [x[k - 1], x[n - k]] if k else None}


def summarize(attempts):
    cells = {}
    for cell in sorted({b['cell'] for b in attempts}):
        blocks = sorted((b for b in attempts if b['accepted'] and b['cell'] == cell), key=lambda b: b['block'])
        rows = [r for b in blocks for r in b['rows']]
        if not rows:
            continue
        calls = rows[0]['samples']['reference']['iterations']
        measurements = {}
        for metric in ('wall_ns', 'cpu_ns'):
            ratios = {}
            for a, b in RATIOS:
                def pair(row):
                    return row['samples'][a][metric] / row['samples'][b][metric]
                primary = [median(r['samples'][a][metric] for r in block['rows'])
                           / median(r['samples'][b][metric] for r in block['rows']) for block in blocks]
                paired = [median(pair(r) for r in block['rows']) for block in blocks]
                ratios[a + '/' + b] = {'primary_block_ratio_of_arm_medians': distribution(primary),
                    'block_median_of_quartet_ratios': distribution(paired), 'quartet_ratios': distribution([pair(r) for r in rows])}
            measurements[metric] = {'median_ns_per_operation': {
                arm: median(r['samples'][arm][metric] for r in rows) / calls for arm in ARMS}, 'ratios': ratios}
        cells[cell] = {'kind': 'cid', 'blocks': len(blocks), 'quartets': len(rows), 'measurements': measurements}
    return cells


def grade(sample, calls):
    expected = (CID, 334, 1024, calls)
    received = tuple(sample[k] for k in ('cid', 'bytes', 'warmups', 'iterations'))
    if received != expected or min(sample['cpu_ns'], sample['wall_ns']) <= 0:
        raise ValueError(sample)


def regrade(original):
    attempts = original['attempts']
    pids = set()
    for block in attempts:
        good = not block['foreign_holder_after']
        for shift, row in enumerate(block['rows']):
            order = block['order']
            if row['order'] != order[shift:] + order[:shift]:
                raise ValueError((block['block'], row['order']))
            for arm in row['order']:
                sample = row['samples'][arm]
                grade(sample, 131072)
                if not sample['sha'] or sample['pid'] in pids or sample['affinity'] != [66] or sample['nice'] != 19:
                    raise ValueError(sample)
                pids.add(sample['pid'])
                sibling_busy, sibling_idle = sample['sibling_busy_idle']
                good &= sibling_busy == 0 and sibling_idle > 0 and sample['cpu_ns'] / sample['wall_ns'] >= .99
            if row['samples']['held']['argv'] != row['samples']['null']['argv']:
                raise ValueError('held and null must invoke the same product')
        if block['accepted'] != good:
            raise ValueError((block['block'], block['attempt'], good))
    results = {'all_children': len(pids), 'accepted_children': 16 * sum(b['accepted'] for b in attempts), 'cells': summarize(attempts)}
    if results != original['results']:
        raise ValueError('original process counts or cell measurements differ')
    return results


def cell_roles(args):
    if args.comparison == 'historical':
        return {cc: (('rust', 'rustc'), ('db4230f2', compiler), ('c10c24f6', compiler))
                for cc, compiler in [('clang', 'clang-18'), ('gcc', 'gcc-13')][:2 if args.all else 1]}
    return {label: (reference, ('before', 'clang-18'), ('after', 'clang-18'))
            for label, reference in [('rust', ('rust', 'rustc')), ('cpp', ('cpp', 'clang++-18'))]}


def observe(args, executable, sample, calls):
    before, cpu, wall = cpu_ticks(args.sibling), child_cpu(), time.monotonic_ns()
    argv = [str(executable), str(sample), str(calls)]
    with subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                          preexec_fn=lambda: os.nice(19)) as child:
        output, errors = child.communicate()
    elapsed, used, after = time.monotonic_ns() - wall, round((child_cpu() - cpu) * 1e9), cpu_ticks(args.sibling)
    if child.returncode:
        raise RuntimeError((argv, errors))
    result = json.loads(output)
    grade(result, calls)
    return dict(result, pid=child.pid, argv=argv, outer_wall_ns=elapsed, outer_cpu_ns=used,
                sibling_ticks=after[0] - before[0] if before[0] is not None else 0,
                sibling_idle_ticks=after[1] - before[1] if before[1] is not None else None)


def run(args, original):
    roles = cell_roles(args)
    images = {}
    for reference, held, new in roles.values():
        for role, compiler in (reference, held, new):
            if (role, compiler) not in images:
                images[role, compiler] = (args.programs / 'programs' / role / compiler / 'cid_clock'
                    if args.programs else build(args, role, compiler, example='cid_clock'))
    sample = (args.programs / 'parent.cbor' if args.programs else source(args, True) / 'bench-inputs/block_sha256/parent.cbor')
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    checks = {role + '/' + compiler: observe(args, image, sample, 1) for (role, compiler), image in images.items()}
    if args.check_only:
        return {'checks': checks, 'attempts': [], 'cells': {}}
    orders = [('reference',) + order for order in permutations(ARMS[1:])]
    if args.original_order:
        jobs = [(b['block'], b['cell'], b['order']) for b in original['attempts'] if b['accepted']]
        jobs.sort(key=lambda item: item[0])
    else:
        jobs = [(0, cell, orders[i % len(orders)]) for cell in roles for i in range(args.blocks)]
        random.Random(args.seed).shuffle(jobs)
        jobs = [(i, cell, order) for i, (_, cell, order) in enumerate(jobs)]
    calls = 131072 if args.original_order else args.calls
    pending = deque((index, cell, list(order), 1) for index, cell, order in jobs)
    attempts = []
    while pending:
        index, cell, order, number = pending.popleft()
        reference, held, new = roles[cell]
        programs = dict(zip(ARMS, (reference, held, held, new), strict=True))
        rows = []
        for shift in range(4):
            rotated = order[shift:] + order[:shift]
            rows.append({'order': rotated, 'samples': {arm: observe(args, images[programs[arm]], sample, calls) for arm in rotated}})
        good = all(s['cpu_ns'] / s['wall_ns'] >= args.min_cpu_wall and not s['sibling_ticks']
                   and (not args.original_order or s['sibling_idle_ticks'] > 0)
                   for row in rows for s in row['samples'].values())
        attempts.append({'block': index, 'cell': cell, 'order': order, 'attempt': number, 'rows': rows, 'accepted': good})
        if not good:
            if number >= args.max_attempts:
                raise RuntimeError(f'{cell} block {index} had {number} refused attempts')
            pending.append((index, cell, order, number + 1))
    return {'checks': checks, 'attempts': attempts, 'cells': summarize(attempts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument('--comparison', choices=('historical', 'matched'), default='historical')
    parser.add_argument('--all', action='store_true', help='include the original GCC and Clang cells')
    parser.add_argument('--original-order', action='store_true', help='use all 24 original blocks and 131,072 calls per child')
    parser.add_argument('--history', action='store_true', help='regrade all 848 original processes without rebuilding')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--programs', type=Path, help='prepared CID program tree and parent.cbor')
    parser.add_argument('--calls', type=int, default=4096)
    parser.add_argument('--blocks', type=int, default=2)
    parser.add_argument('--seed', type=int, default=731923)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--sibling', type=int)
    parser.add_argument('--min-cpu-wall', type=float)
    parser.add_argument('--max-attempts', type=int, default=32)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    resolve(args)
    if args.original_order:
        if args.comparison != 'historical':
            parser.error('--original-order selects the original compiler roles')
        args.all = True
        if not args.history and (args.cpu is None or args.sibling is None):
            parser.error('--original-order requires --cpu and its --sibling to grade the quiet SMT interval')
    if args.min_cpu_wall is None:
        args.min_cpu_wall = .99 if args.original_order else .90
    started = time.monotonic()
    with lzma.open(HERE / 'original-clock.json.xz', 'rt') as source_file:
        original = json.load(source_file)
    report = {'original': regrade(original), 'fresh': {} if args.history else run(args, original)}
    report['seconds'] = time.monotonic() - started
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, separators=(',', ':')) + '\n')
    print(f"{report['original']['all_children']} original children; {sum(c['blocks'] for c in report['fresh'].get('cells', {}).values())} fresh admitted blocks")


if __name__ == '__main__':
    main()
