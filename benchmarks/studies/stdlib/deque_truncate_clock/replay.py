"""Run and regrade the original deque truncate, clear and refill schedules."""
import argparse
from collections import defaultdict
import ctypes
import gzip
from itertools import product
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[3])]
from benchmarks.studies.stdlib.deque_transfer_clock.clock import grade, json_lines
from benchmarks.studies.stdlib.deque_transfer_clock.prepare import arguments
from benchmarks.studies.stdlib.deque_transfer_clock.wrap_products import LAYOUTS
from benchmarks.toolchain_sources import issuer_lock
from prepare import KINDS, PINS, cpp, issued, source

ROLES = {
    'fixed': {'vive': ('fixed', 'vive'), 'rust': ('fixed', 'rust')},
    'layout': {'fixed': ('fixed', 'rust'), 'vive': ('selected', 'vive'), 'rust': ('selected', 'rust')},
    'runs': {'masked': ('masked', 'vive'), 'runs': ('runs', 'vive'), 'rust': ('masked', 'rust')},
}
BASE = {'fixed': 'fixed', 'layout': 'selected', 'runs': 'masked'}
QUICK = {
    'fixed': [('suffix_owner', 4096, 3)],
    'layout': [('suffix_owner', 4096, 6)],
    'runs': [('suffix_word', 4096, 4), ('suffix_owner', 4096, 3)],
}
CONTROL_CASES = [('suffix_word', 4096, 4), ('suffix_owner', 4096, 6)]
CHECK_SIZES = (0, 1, 4, 17, 4096, 65536)


def oracle(tree):
    sys.path.insert(0, str(tree / 'core/bench/deque-truncate'))
    from measure import model
    import paired_lifecycle
    return lambda kind, n, mode: model(n, mode)[0], paired_lifecycle


def clients(args, output, controls):
    if controls:
        role = 'runs' if args.family == 'runs' else BASE[args.family]
        arms = {
            'before': (issued(args, role, 'before'), 'vive'),
            'after': (issued(args, role, 'after'), 'vive'),
            'cpp': (cpp(args, role), 'cpp'),
            'rust': (issued(args, role), 'rust'),
        }
    else:
        arms = {arm: (issued(args, role), lang) for arm, (role, lang) in ROLES[args.family].items()}
    for arm, (directory, language) in arms.items():
        for kind, layout in product(KINDS, LAYOUTS):
            client = output / f'{kind}-{arm}-{layout}'
            client.symlink_to(directory / f'{kind}-{language}-{layout}')
    return arms


def complete_results(output, arms, digest, kinds=KINDS):
    checked = 0
    for kind, layout, arm, n, mode in product(kinds, LAYOUTS, arms, CHECK_SIZES, range(8)):
        exe = output / f'{kind}-{arm}-{layout}'
        result = subprocess.check_output([exe, str(n), str(mode), '1'], text=True)
        if int(result.split()[0]) != digest(kind, n, mode):
            raise ValueError(f'{exe.name} {n} {mode} returned the wrong sequence digest')
        checked += 1
    return checked


def expected_owners(n, mode):
    tags = [(i * 2654435761 + 97) & ((1 << 64) - 1) for i in range(2 * n)]
    front = 0 if mode in (0, 2) else n // 4
    original = list(reversed(tags[:front])) + tags[front:n]
    keep, extra = n, 0
    if mode in (2, 3, 5):
        keep = n // 2
    elif mode in (4, 6):
        keep = 0
    if mode == 5:
        extra = n - n // 2
    elif mode == 6:
        extra = n
    live = original[:keep] + tags[n:n + extra]
    return live, original[keep:] + live


def settlement(control, digest):
    word = ctypes.c_uint64
    callback = ctypes.CDLL(str(control / 'settlement.so')).check_suffix_owner
    callback.argtypes = [word, word, *([ctypes.POINTER(word)] * 3)]
    callback.restype = word
    checked = 0
    for n, mode in product(CHECK_SIZES, range(8)):
        live, closed = expected_owners(n, mode)
        buffer = word * (4 * n + 1)
        kept, destroyed, sizes = buffer(), buffer(), (word * 2)()
        value = callback(n, mode, kept, destroyed, sizes)
        words = lambda values: [w for tag in values for w in (tag, tag ^ 90)]
        if (value != digest('suffix_owner', n, mode) or list(sizes) != [len(live), len(closed)]
                or list(kept[:2 * sizes[0]]) != words(live)
                or list(destroyed[:2 * sizes[1]]) != words(closed)):
            raise ValueError(f'C++ suffix settlement differs at {n}, mode {mode}')
        checked += 1
    return checked


def selections(output, plan, baseline, candidate, stem='strategies'):
    samples = {row['pid']: row for row in json_lines(output / (stem + '-samples.jsonl'))}
    ratios = defaultdict(list)
    for group in json_lines(output / (stem + '-groups.jsonl')):
        if group['accepted']:
            rows = [samples[pid] for pid in group['pids']]
            times = {row['arm']: row['elapsed_ns'] / row['repeats'] for row in rows}
            ratios[tuple(group['case'])].append(times[candidate] / times[baseline])
    result = []
    for kind, n, mode in dict.fromkeys(tuple(case[:3]) for case in plan['cases']):
        cuts = [statistics.quantiles(ratios[kind, n, mode, layout], n=4, method='inclusive') for layout in LAYOUTS]
        faster = all(median <= .95 and upper < 1 for _, median, upper in cuts)
        slower = all(median >= 1.05 and lower > 1 for lower, median, _ in cuts)
        result.append({'kind': kind, 'n': n, 'mode': mode, 'driver_first': cuts[0], 'kernel_first': cuts[1],
                       'material': 'faster' if faster else 'slower' if slower else 'neither'})
    return result


def run_clock(args, out, stem, plan, arms, digest, operator):
    for arm, (directory, language) in arms.items():
        witness = directory / ('qualification-' + language + '.json')
        with issuer_lock(witness):
            if not witness.is_file():
                record = {'complete_results': complete_results(out, [arm], digest)}
                temporary = witness.with_suffix('.pending')
                temporary.write_text(json.dumps(record) + '\n')
                temporary.replace(witness)
    if args.profile == 'original':
        cells = [tuple(case) for case in plan['cases']]
        target = plan['target_ms']
    else:
        cases = CONTROL_CASES if args.profile == 'controls' else QUICK[args.family]
        cells = [(*case, layout) for case, layout in product(cases, LAYOUTS)]
        target = 20
    operator.measure(out, args.cpu, cells, digest, args.target_ms or target, modes=dict.fromkeys(arms, 0),
                     seed=plan['seed'] if args.seed is None else args.seed, name=stem)


def summarize(args, out, stem, digest, operator, retained):
    result = grade(out, stem, digest)
    plan = json.loads((out / (stem + '-protocol.json')).read_text())
    if args.profile == 'controls':
        result['comparisons'] = {f'after/{arm}': selections(out, plan, arm, 'after', stem)
                                 for arm in ('before', 'cpp', 'rust')}
    elif args.family == 'fixed':
        operator.write_ratios(out, stem)
    else:
        baseline, candidate = ('fixed', 'vive') if args.family == 'layout' else ('masked', 'runs')
        operator.strategy_ratios(out, baseline, candidate)
        result['selection'] = selections(out, plan, baseline, candidate)
    if args.profile == 'recorded':
        if (out / (stem + '-ratios.tsv')).read_bytes() != retained(stem + '-ratios.tsv'):
            raise ValueError('paired ratio table differs from the original physical tape')
        if args.family != 'fixed' and result['selection'] != json.loads(retained('selection.json')):
            raise ValueError('material decisions differ from the original producer')
    result.update(family=args.family, profile=args.profile, source=PINS['sources'])
    (out / 'report.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f'{args.family} {args.profile}: {result["physical_children"]} children, '
          f'{result["admitted_groups"]} admitted groups')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=ROLES)
    arguments(parser)
    parser.set_defaults(cache=Path(tempfile.gettempdir()) / 'vive-deque-truncate-clock')
    parser.add_argument('--profile', default='quick',
                        choices=('quick', 'original', 'recorded', 'qualify', 'histories', 'controls',
                                 'controls-qualify', 'word-diagnostic'))
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--target-ms', type=int)
    parser.add_argument('--instructions', action='store_true', help='collect native Callgrind regions in the word diagnostic')
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--after-core', type=Path)
    parser.add_argument('--cxx', default='clang++-18')
    args = parser.parse_args()
    if args.profile != 'recorded' and args.cpu is None:
        args.cpu = min(os.sched_getaffinity(0))
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix='vive-deque-truncation-'))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    digest, operator = oracle(source(args, BASE[args.family]))
    if args.profile == 'word-diagnostic':
        if args.family != 'layout':
            parser.error('the word diagnostic uses the selected layout')
        from mechanisms import run
        run(args, out, operator, digest)
        return
    if args.profile == 'histories':
        from histories import check
        check(args, out)
        return

    retained_dir = HERE / 'original' / args.family
    retained = lambda name: gzip.decompress((retained_dir / (name + '.gz')).read_bytes())
    historical = 'suffix' if args.family == 'fixed' else 'strategies'
    plan = json.loads(retained(historical + '-protocol.json'))
    controls = args.profile.startswith('controls')
    stem = 'controls' if controls else historical
    if args.profile == 'recorded':
        for suffix in ('-protocol.json', '-samples.jsonl', '-groups.jsonl'):
            (out / (stem + suffix)).write_bytes(retained(stem + suffix))
    else:
        arms = clients(args, out, controls)
        if args.profile in ('qualify', 'controls-qualify'):
            result = {'complete_results': complete_results(out, arms, digest)}
            if controls:
                result['cpp_complete_owner_sequences'] = settlement(arms['cpp'][0], digest)
            (out / 'report.json').write_text(json.dumps(result, indent=2) + '\n')
            return
        run_clock(args, out, stem, plan, arms, digest, operator)
    summarize(args, out, stem, digest, operator, retained)


if __name__ == '__main__':
    main()
