"""Count branches in three calls over resident word or borrowed two-word owner slices."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import functools
import io
import json
import os
from pathlib import Path
import platform
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.owner_iterator_branches import length_control, products

KINDS = ('iter_owner', 'iter_word')
LAYOUTS = ('clock-first', 'kernel-first')
MODES = {1: 'forward', 2: 'reverse', 3: 'alternating'}
REPEATS = 3
MASK = (1 << 64) - 1
EVENTS = {'Ir': 'instructions', 'Bc': 'conditional_branches', 'Bcm': 'mispredictions',
          'D1mr': 'simulated_D1_read_misses'}


@functools.cache
def digest(records, mode):
    # Compare each value to the middle key; all owners contain two words.
    left, right, result = 0, records - 1, 7
    for step in range(records):
        backward = mode == 2 or (mode == 3 and step % 2 == 1)
        index = right if backward else left
        right -= backward
        left += not backward
        order = 0 if index < records // 2 else 1 if index == records // 2 else 2
        result = (33 * result + order) & MASK
    return (result * REPEATS) & MASK


def cells(args):
    all_cells = [(kind, n, mode, layout) for kind in KINDS for layout in LAYOUTS
                 for n, mode in [(4096, 1), (65536, 1), (65536, 2), (65536, 3)]
                 if kind == 'iter_owner' or mode == 1]
    if not args.full and not any((args.kind, args.records, args.mode, args.layout)):
        return [('iter_owner', 4096, 1, 'clock-first')]
    return [cell for cell in all_cells if all(wanted is None or value == wanted for value, wanted
            in zip(cell, (args.kind, args.records, args.mode, args.layout)))]


def originals(repo):
    result = {}
    for source in ('original', 'candidate'):
        path = products.TRAVERSAL + '/owner-order/results/' + source + '-instructions.tsv'
        data = products.command(['git', '-C', repo, 'show', products.REPORT + ':' + path])
        for row in csv.DictReader(io.StringIO(data), delimiter='\t'):
            role = row['arm'] if row['arm'] != 'vive' else source
            key = role, row['kind'], int(row['n']), int(row['mode']), row['layout']
            result[key] = {event: int(row[label]) for event, label in EVENTS.items()}
    return result


def profile(image, trace, records, mode, check_only):
    argv = [image, records, mode, REPEATS]
    if not check_only:
        argv = ['valgrind', '--quiet', '--tool=callgrind', '--collect-atstart=no',
                '--toggle-collect=state_query', '--dump-instr=yes', '--branch-sim=yes', '--cache-sim=yes',
                '--callgrind-out-file=' + str(trace), *argv]
    env = os.environ.copy()
    env.pop('LD_BIND_NOW', None)
    observed = int(products.command(argv, env=env).split()[0])
    expected = digest(records, mode)
    if observed != expected:
        raise RuntimeError(f'{image} returned {observed}; expected {expected}')
    if check_only:
        return observed, {}
    with trace.open() as source:
        for line in source:
            if line.startswith('events:'):
                events = line.split()[1:]
            elif line.startswith('totals:'):
                values = list(map(int, line.split()[1:]))
    counters = dict(zip(events, values))
    return observed, {event: counters[event] for event in EVENTS}


def run(args, output):
    selected = cells(args)
    if not selected:
        raise SystemExit('No historical shape matches these filters.')
    roles = list(dict.fromkeys(args.role or products.ROLES))
    if args.common_length and 'after' not in roles:
        roles.append('after')
    if 'rust' in roles and args.rustc is None:
        args.rustc = products.command(['rustup', 'which', '--toolchain', '1.88.0', 'rustc']).strip()
    output.mkdir(parents=True, exist_ok=True)
    profiles = output / 'profiles'
    profiles.mkdir(exist_ok=True)
    tools = [('clang', args.clang)]
    if 'cpp' in roles:
        tools.append(('clang++', args.clangxx))
    if 'rust' in roles:
        tools.append(('rustc', args.rustc))
    if not args.check_only:
        tools.append(('valgrind', 'valgrind'))
    versions = {name: products.command([exe, '--version']).splitlines()[0] for name, exe in tools}
    product_dir = (args.products or (output / 'products' if args.artifacts else args.issuer_cache / 'resident')).resolve()
    images, workers = products.prepared(args, product_dir, roles, sorted({c[0] for c in selected}), versions)
    common_length_checks = 0
    if args.common_length and any(cell[0] == 'iter_owner' for cell in selected):
        control, common_length_checks = length_control.build(args, product_dir, output / 'common-length', workers['after/iter_owner'])
        images.update(control)
        roles.append('common-length')
    recorded = originals(args.repo)
    def observe(job):
        role, kind, n, mode, layout = job
        image = images[role, kind, layout]
        trace = profiles / f'{role}-{kind}-{n}-{mode}-{layout}.callgrind'
        checksum, events = profile(image, trace, n, mode, args.check_only)
        row = dict(role=role, kind=kind, records=n, mode=MODES[mode], layout=layout,
                   calls=REPEATS, digest=checksum, events=events)
        if job in recorded:
            row['original_events'] = recorded[job]
            row['event_deltas'] = {name: value - recorded[job][name] for name, value in events.items()}
        return row
    jobs = [(role, *cell) for role in roles for cell in selected if (role, cell[0], cell[3]) in images]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(observe, jobs))
    word_equal = {layout: images['original', 'iter_word', layout].read_bytes()
                  == images['candidate', 'iter_word', layout].read_bytes() for layout in LAYOUTS
                  if ('original', 'iter_word', layout) in images and ('candidate', 'iter_word', layout) in images}
    return dict(study='core-owner-iterator-branches', host=platform.platform(), rows=rows, workers=workers,
                original_issuer=products.ISSUER, original_source=products.ORIGINAL,
                measured_candidate_source=products.MEASURED_ORDERED, published_candidate_source=products.ORDERED,
                candidate_issuer=products.ORDERED, before=products.BEFORE, after=products.AFTER, original_word_and_candidate_elf_equal=word_equal,
                product_directory=str(product_dir), common_length_checks=common_length_checks, tool_versions=versions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--issuer-cache', type=Path, default=ROOT / '.research-cache/owner-iterator-branches')
    parser.add_argument('--products', type=Path, help='reuse or prepare both linked layouts per provider here')
    parser.add_argument('--fresh', action='store_true', help='reissue the requested product sources')
    parser.add_argument('--original-core', type=Path)
    parser.add_argument('--candidate-core', type=Path)
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--core', type=Path)
    parser.add_argument('--clang', default='clang-18')
    parser.add_argument('--clangxx', default='clang++-18')
    parser.add_argument('--rustc', help='defaults to rustup toolchain 1.88.0')
    parser.add_argument('--role', choices=products.ROLES, action='append')
    parser.add_argument('--kind', choices=KINDS)
    parser.add_argument('--records', choices=(4096, 65536), type=int)
    parser.add_argument('--mode', choices=tuple(MODES), type=int)
    parser.add_argument('--layout', choices=LAYOUTS)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--common-length', action='store_true', help='compare the checked owner worker with one common bound')
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-owner-iter-') as temp:
        report = run(args, (args.artifacts or Path(temp)).resolve())
    text = json.dumps(report, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
