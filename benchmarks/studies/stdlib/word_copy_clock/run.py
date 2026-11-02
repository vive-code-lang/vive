"""Time the original destructive overlap copy with both native link orders."""
import argparse
from collections import defaultdict, deque
from functools import cache
import gzip
import json
import os
from pathlib import Path
import random
import resource
from statistics import median, quantiles
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import HERE, ROOT, prepare

sys.path.insert(0, str(HERE.parents[1] / 'ffmpeg'))
from sibling_ticks import sample, sibling_of


@cache
def digest(n, mode):
    source, destination = (n // 4, 0) if mode else (0, n // 4)
    words = list(range(n))
    words[destination:destination + n // 2] = words[source:source + n // 2]
    value = 232
    for word in reversed(words):
        value = (33 * value + word) % 2**64
    return (33 * value + 999) % 2**64


def child_cpu():
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    return used.ru_utime + used.ru_stime


def run_child(products, case, arm, calls, sibling, phase, block):
    other, n, mode, layout = case
    role = 'checked' if arm == 'checked' else other
    argv = [products / role / layout, str(n), str(mode), str(calls)]
    before, used = sample(sibling), child_cpu()
    start = time.monotonic_ns()
    child = subprocess.run(argv, text=True, stdout=subprocess.PIPE, check=True)
    wall = time.monotonic_ns() - start
    cpu = child_cpu() - used
    after = sample(sibling)
    value, elapsed = map(int, child.stdout.split())
    if value != digest(n, mode) * calls % 2**64 or elapsed <= 0:
        raise ValueError(f'{role}/{layout} returned {value} and {elapsed} for {case}')
    return dict(case=case, arm=arm, role=role, phase=phase, block=block, repeats=calls,
                wall_ns=wall, cpu_wall=cpu * 1e9 / wall, elapsed_ns=elapsed, result=value,
                sibling_ticks=after[0] - before[0] if before is not None else None)


def quiet(rows):
    return all(r['cpu_wall'] >= .98 and r['sibling_ticks'] == 0 for r in rows)


def paired_rows(subjects, groups, cases):
    cells = defaultdict(list)
    for group in groups:
        if group['accepted']:
            cells[tuple(group['case'])].append({subjects[i]['arm']: subjects[i] for i in group['subjects']})
    rows = []
    for other, n, mode, layout in cases:
        pairs = cells[other, n, mode, layout]
        times = {arm: [p[arm]['elapsed_ns'] / p[arm]['repeats'] for p in pairs] for arm in ('checked', 'other')}
        ratios = [a / b for a, b in zip(times['checked'], times['other'])]
        q25, center, q75 = quantiles(ratios, n=4, method='inclusive')
        rows.append(dict(other=other, n=n, direction=('right', 'left')[mode], layout=layout,
                         pairs=len(pairs), calls_per_child=pairs[0]['checked']['repeats'],
                         checked_ns=round(median(times['checked'])), other_ns=round(median(times['other'])),
                         q25=q25, paired_median=center, q75=q75))
    return rows


def regrade(original):
    subjects, groups = original['subjects'], original['groups']
    for row in subjects:
        _, n, mode, _ = row['case']
        if row['result'] != digest(n, mode) * row['repeats'] % 2**64:
            raise ValueError('Original subject disagrees with the complete-owner result')
    if any(g['accepted'] != quiet([subjects[i] for i in g['subjects']]) for g in groups):
        raise ValueError('Original pair admission disagrees with its two subjects')
    table = paired_rows(subjects, groups, original['protocol']['cases'])
    if table != original['reported']:
        raise ValueError('Original paired statistics disagree with the retained table')
    return table


def measure(args, original, products):
    protocol = original['protocol']
    cases = [tuple(case) for case in protocol['cases']]
    orders = protocol['orders'] if args.original_orders else protocol['orders'][:2]
    repeats = {case: row['calls_per_child'] if args.original_orders else args.calls
               for case, row in zip(cases, original['reported'])}
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    sibling = sibling_of(cpu)
    if args.original_orders and sibling is None:
        raise ValueError('The original admission rule requires an observable SMT sibling')
    subjects, groups = [], []
    if args.original_orders:
        for case in cases:
            subjects.extend(run_child(products, case, arm, protocol['pilot_calls'], sibling, 'pilot', None)
                            for arm in orders[0])
    jobs = [(case, block, order) for case in cases for block, order in enumerate(orders)]
    random.Random(protocol['seed']).shuffle(jobs)
    queue = deque(jobs)
    while queue:
        case, block, order = queue.popleft()
        if args.original_orders:
            previous = sample(sibling)[0]
            while True:
                time.sleep(.075)
                current = sample(sibling)[0]
                if current == previous:
                    break
                previous = current
        offset = len(subjects)
        rows = [run_child(products, case, arm, repeats[case], sibling, 'full', block) for arm in order]
        eligible = quiet(rows)
        accepted = eligible if args.original_orders else True
        subjects.extend(rows)
        groups.append(dict(case=case, block=block, subjects=[offset, offset + 1], quiet=eligible, accepted=accepted))
        if not accepted:
            queue.append((case, block, order))
    return dict(cpu=cpu, sibling=sibling, mode='original-orders' if args.original_orders else 'bounded',
                copied_words=32768, copied_bytes=262144, owner_words=65536, shift_words=16384,
                subjects=subjects, groups=groups, paired=paired_rows(subjects, groups, cases))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--treatment', choices=('word-only', 'general-scalar'), default='word-only')
    parser.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_WORD_COPY_CLOCK_CACHE',
                       Path(tempfile.gettempdir()) / 'vive-word-copy-clock')))
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--calls', type=int, default=32, help='copies per bounded child')
    parser.add_argument('--original-orders', action='store_true', help='use the original calls, orders and admission')
    parser.add_argument('--regrade', action='store_true', help='recompute the historical table from its original children')
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    with gzip.open(HERE / 'originals.json.gz', 'rt') as f:
        original = json.load(f)[args.treatment]
    if args.regrade:
        print(json.dumps(dict(qualification=original['qualification'], paired=regrade(original)), indent=2))
        return
    cache_dir = args.cache.resolve()
    prepare(cache_dir, [args.treatment], args.repo, args.lake)
    products = cache_dir / 'products' / args.treatment
    bindings = json.loads((products / 'bindings.json').read_text())
    fields = ('role', 'layout', 'address', 'address_mod64', 'linked_bytes', 'original_size')
    extents = [{k: b[k] for k in fields} for b in bindings]
    report = measure(args, original, products)
    report.update(treatment=args.treatment, bindings=extents,
                  original_bindings_reproduced=extents == [{k: b[k] for k in fields} for b in original['bindings']],
                  digest_controls=len(json.loads((products / 'controls.json').read_text())))
    if args.artifacts:
        args.artifacts.mkdir(parents=True, exist_ok=True)
        (args.artifacts / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(dict(treatment=args.treatment, mode=report['mode'], cpu=report['cpu'],
                          children=len(report['subjects']), attempts=len(report['groups']),
                          admitted=sum(g['accepted'] for g in report['groups']),
                          original_bindings_reproduced=report['original_bindings_reproduced'],
                          paired=report['paired']), indent=2))


if __name__ == '__main__':
    main()
