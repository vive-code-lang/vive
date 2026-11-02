#!/usr/bin/env python3
"""Time the original partial, membership-proof and direct-fold reference release implementations."""
import argparse
import csv
import importlib.util
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core
from benchmarks.studies.core.resources.issuer import elf

PINS = {'parent': 'c331b77748ea2a6aa96df6e481cb58a793c6c5ec',
        'first': 'af391c0490f7a78f87ed7e1cff3e6e66fb0bba80',
        'direct': '419af4f96da48be3b3199787093df02e57f634c7'}
SOURCE = 'core/bench/resource/fault-stack/timing'
spec = importlib.util.spec_from_file_location('reference_disposer_timing', ROOT / SOURCE / 'run.py')
timing = importlib.util.module_from_spec(spec)
spec.loader.exec_module(timing)
SHAPES = dict(zip(('record8', 'buffer256', 'compact256', 'indexed256', 'buffer4096'), timing.SHAPES, strict=True))


def workload(repo, cache):
    target = cache / 'workload'
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=cache) as scratch:
                tree = Path(scratch) / 'source'
                tree.mkdir()
                archive(repo, PINS['direct'], [SOURCE + '/' + f for f in
                        ('ReleaseBench.lean', 'explicit.tsv', 'direct.tsv', 'replay.tsv')], tree)
                (tree / SOURCE).rename(target)
    return target


def program(role, args, cache, workload):
    pin = PINS[role]
    supplied = getattr(args, role + '_core')
    core = supplied.resolve() if supplied else prepare_core(args.repo, cache, pin)
    native = core / '.lake/build/bin/nativeC'
    if not native.exists():
        with issuer_lock(core.parent / 'native-build'):
            if not native.exists():
                subprocess.run([args.lake, 'build', 'nativeC'], cwd=core, check=True)
    compiler_name = Path(shutil.which(args.cc) or args.cc).resolve().name
    product = cache / 'actors' / compiler_name / pin
    with issuer_lock(product):
        if not product.is_dir():
            with tempfile.TemporaryDirectory(dir=product.parent) as scratch:
                out = Path(scratch) / 'build'
                out.mkdir()
                timing.build(core, 'release', out, args.lean, args.cc, source=workload / 'ReleaseBench.lean')
                out.rename(product)
    return product / 'release', core


def ordinary_exports(repo, builds):
    root = 'core/bench/resource/'
    paths = [root + 'fault-stack/stack.vive', root + 'escaping-choice/unwind.vive',
             root + 'escaping-choice/handles.vive', root + 'escaping-choice/choice.vive']
    cases = [('fault_stack', paths[0], []), ('unwind_choice', paths[1], ['--trust-foreign-module', paths[2]])]
    with tempfile.TemporaryDirectory(prefix='vive-disposer-exports-') as scratch:
        tree = Path(scratch)
        archive(repo, PINS['direct'], paths, tree)
        result = {}
        for name, file, options in cases:
            expected = None
            sizes = {}
            for role, (_, core) in builds.items():
                flags = [str(tree / opt) if opt.endswith('.vive') else opt for opt in options]
                unit = subprocess.check_output([core / '.lake/build/bin/nativeC', 'export', tree / file,
                                               name, 'vive_' + name, *flags],
                                               env={**os.environ, 'VIVE_STDLIB': str(core / 'std')})
                if expected is None:
                    expected = unit
                elif unit != expected:
                    raise ValueError(f'{role} changed the original {name} ordinary application unit')
                sizes[role] = len(unit)
            result[name] = {'source': file, 'generated_C_bytes': sizes, 'identical': True}
        return result


def observed_digests(workload):
    with (workload / 'direct.tsv').open() as stream:
        rows = csv.DictReader(stream, delimiter='\t')
        return {(r['shape'], int(r['n']), int(r['reps'])): int(r['digest']) for r in rows}


def sibling_of(cpu):
    siblings = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list').read_text().strip()
    values = set()
    for group in siblings.split(','):
        low, _, high = group.partition('-')
        values.update(range(int(low), int(high or low) + 1))
    return next(iter(values - {cpu}), None)


def measure(actors, shapes, digests, comparisons, blocks, seed, sibling):
    rng = random.Random(seed)
    arms = [(role, label) for role in comparisons for label in shapes]
    accepted = {cell: [0, 0] for cell in arms}
    observations = []
    for block in range(3 * blocks):
        rng.shuffle(arms)
        for role, label in arms:
            counts = accepted[role, label]
            if sum(counts) == blocks:
                continue
            first = rng.randrange(2)
            if counts[first] == blocks // 2:
                first = 1 - first
            order = [role, 'parent'] if first else ['parent', role]
            before = timing.busy_ticks(sibling) if sibling is not None else 0
            sample = {}
            for actor in order:
                elapsed, digest = timing.observe(actors[actor], shapes[label])
                if digest != digests[shapes[label]]:
                    raise ValueError(f'{actor} changed the retained disposal digest for {label}')
                sample[actor] = elapsed
            ticks = timing.busy_ticks(sibling) - before if sibling is not None else 0
            if ticks == 0:
                counts[first] += 1
            observations.append({'shape': label, 'role': role, 'order': order, 'offer': block + 1,
                                 'sibling_ticks': ticks, 'accepted': ticks == 0, 'ns': sample, 'digest': digest})
        if all(sum(counts) == blocks for counts in accepted.values()):
            break
    ratios = {}
    for role, label in arms:
        if accepted[role, label] != [blocks // 2, blocks // 2]:
            raise ValueError(f'insufficient idle-sibling pairs for {role}/{label}; select an idle physical core')
        data = [r['ns'][role] / r['ns']['parent'] for r in observations if
                r['role'] == role and r['shape'] == label and r['accepted']]
        quartiles = statistics.quantiles(data, n=4, method='inclusive')
        ratios.setdefault(role, {})[label] = {'median': statistics.median(data), 'middle_half': [quartiles[0], quartiles[2]]}
    return observations, ratios


def count_instructions(actors, shapes, folder):
    marker = 'l___private_ReleaseBench_0__runOne'
    results = {}
    expected = {}
    for role, actor in actors.items():
        target = folder / role
        target.mkdir(parents=True, exist_ok=True)
        results[role] = {}
        for label, (kind, n, _) in shapes.items():
            profile = target / (label + '.callgrind')
            command = ['valgrind', '--tool=callgrind', '--collect-atstart=no', '--toggle-collect=' + marker,
                       '--log-file=' + str(profile.with_suffix('.log')), '--callgrind-out-file=' + str(profile),
                       actor, kind, str(n), '1']
            _, digest = map(int, subprocess.check_output(command, text=True).split())
            if digest != expected.setdefault(label, digest):
                raise ValueError(f'{role} changed the instruction control digest for {label}')
            count = int(re.search(r'(?m)^totals: (\d+)$', profile.read_text())[1])
            if not count:
                raise ValueError(f'Callgrind did not observe the retained {marker} entry')
            results[role][label] = {'guest_Ir': count, 'runOne_calls': 2, 'digest': digest}
    return results


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=ROOT)
    ap.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_BENCH_CACHE', '/tmp/vive-bench-cache')))
    for role in PINS:
        ap.add_argument('--' + role + '-core', type=Path)
    ap.add_argument('--lake', default='lake')
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--cc', default='clang-18')
    ap.add_argument('--shape', choices=SHAPES)
    ap.add_argument('--selection', choices=('first', 'direct', 'both'), default='both')
    ap.add_argument('--cpu', type=int)
    ap.add_argument('--sibling', type=int)
    ap.add_argument('--blocks', type=int, help='accepted pairs per shape and implementation, with equal launch orders')
    ap.add_argument('--seed', type=int, default=87013)
    ap.add_argument('--full', action='store_true', help='use all five original shapes and 24 accepted pairs per comparison')
    ap.add_argument('--check-only', action='store_true')
    ap.add_argument('--instructions', action='store_true', help='count the warm and one measured release inside the original runOne function')
    ap.add_argument('--artifacts', type=Path, help='retain raw per-shape Callgrind profiles')
    ap.add_argument('--report', type=Path)
    args = ap.parse_args()
    blocks = args.blocks or (24 if args.full else 4)
    if blocks < 2 or blocks % 2:
        ap.error('--blocks must be even and at least two')
    cache = args.cache.resolve() / 'reference-disposer'
    cache.mkdir(parents=True, exist_ok=True)
    source = workload(args.repo, cache)
    compare = ['first', 'direct'] if args.selection == 'both' else [args.selection]
    roles = ['parent', *compare]
    builds = {role: program(role, args, cache, source) for role in roles}
    actors = {role: row[0] for role, row in builds.items()}
    shapes = {args.shape: SHAPES[args.shape]} if args.shape else SHAPES if args.full else {'record8': SHAPES['record8']}
    digests = observed_digests(source)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    sibling = args.sibling if args.sibling is not None else sibling_of(cpu)
    checked = {}
    for role, actor in actors.items():
        checked[role] = {}
        for label, shape in shapes.items():
            _, digest = timing.observe(actor, shape)
            if digest != digests[shape]:
                raise ValueError(f'{role} changed the original {label} release digest')
            checked[role][label] = digest
    timed = not args.check_only and not args.instructions
    rows, ratios = measure(actors, shapes, digests, compare, blocks, args.seed, sibling) if timed else ([], {})
    instruction_counts = {}
    if args.instructions:
        with tempfile.TemporaryDirectory(prefix='vive-disposer-profiles-') as scratch:
            folder = args.artifacts.resolve() if args.artifacts else Path(scratch)
            instruction_counts = count_instructions(actors, shapes, folder)
    result = {'study': 'core-reference-disposer-proofs', 'revisions': {role: PINS[role] for role in roles},
              'nativeC': {role: elf(builds[role][1] / '.lake/build/bin/nativeC') for role in roles},
              'ordinary_exports': ordinary_exports(args.repo, builds) if args.full else {},
              'shapes': shapes, 'checked': checked,
              'cpu': cpu, 'sibling': sibling, 'seed': args.seed, 'accepted_pairs_per_cell': blocks if timed else 0,
              'host_cc': subprocess.check_output([args.cc, '--version'], text=True).splitlines()[0],
              'lean': subprocess.check_output([args.lean, '--version'], text=True).strip(),
              'instruction_counts': instruction_counts,
              'observations': rows, 'ratios': ratios}
    encoded = json.dumps(result, indent=2) + '\n'
    if args.report:
        args.report.write_text(encoded)
    else:
        print(encoded, end='')


if __name__ == '__main__':
    main()
