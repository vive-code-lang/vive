#!/usr/bin/env python3
"""Measure the original mixed-endian page, cursor declaration and C intervention cohorts."""
import argparse
import itertools
import json
import random
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path

import history
import pages

SHAPES = {'pages': pages.TAPES, 'source': tuple(f'{form}/{cell}' for form in pages.FORMS for cell in pages.SOURCE_TAPES),
          'mechanisms': pages.MECHANISM_TAPES}
BLOCKS = {'pages': 32, 'source': 24, 'mechanisms': 32, 'media': 36}
SEEDS = {'pages': 41249, 'source': 41519, 'mechanisms': 41001, 'media': 41301}


def orders(roles, n):
    if len(roles) == 3:
        cycle = list(itertools.permutations(roles))
    else:
        offsets = (0, 1, 7, 2, 6, 3, 5, 4)
        cycle = [tuple(roles[(i + x) % 8] for x in offsets) for i in range(8)]
    return [cycle[i % len(cycle)] for i in range(n)]


def summarize(rows):
    result = {}
    for cell, group in itertools.groupby(sorted(rows, key=lambda r: r['cell']), key=lambda r: r['cell']):
        blocks = list(group)
        roles = blocks[0]['observations']
        metrics = [m for m in ('cpu', 'wall', 'hybrid') if m in next(iter(roles.values()))]
        result[cell] = {}
        for metric in metrics:
            costs = {r: [b['observations'][r][metric] / b['observations'][r]['calls' if metric == 'hybrid' else 'reps']
                         for b in blocks] for r in roles}
            result[cell][metric + '_ns_per_call'] = {r: statistics.median(values) for r, values in costs.items()}
            left = 'broad-common' if 'broad-common' in costs else 'broad' if 'broad' in costs else 'base'
            result[cell][metric + '_paired_ratios'] = {left + '/' + right: statistics.median(x / y for x, y in zip(costs[left], values))
                                                     for right, values in costs.items() if right != left}
    return result


def page_observation(driver, cell, product, repeats):
    tape = history.HERE / 'tapes' / (cell.split('/')[-1] + '.bin')
    return json.loads(subprocess.check_output([driver, tape, str(repeats), product]))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('study', choices=('pages', 'source', 'mechanisms', 'media'))
    cli.add_argument('--repo', type=Path, default=history.REPO)
    cli.add_argument('--cache', type=Path, default=history.REPO / '.research-cache/benchmarks/page-cursors')
    cli.add_argument('--packet', type=Path, help='Extracted original local-byte-cursors packet for archived issuers and media controls')
    cli.add_argument('--lake', default='lake')
    cli.add_argument('--cc', default=shutil.which('clang-18') or 'clang')
    cli.add_argument('--cxx', default=shutil.which('clang++-18') or 'clang++')
    cli.add_argument('--rustc', default='rustc')
    cli.add_argument('--gcc', default='gcc')
    cli.add_argument('--conformance', action='store_true', help='Also verify the 4,020 native tapes and 1,080 private cursor histories')
    cli.add_argument('--cell', action='append', help='Select a named cell; list the cells with --list')
    cli.add_argument('--list', action='store_true')
    cli.add_argument('--full', action='store_true', help='Use all original cells, block counts and repetitions')
    cli.add_argument('--blocks', type=int, help='Override the number of paired blocks per cell')
    cli.add_argument('--repeats', type=int, help='Override the number of calls per fresh process')
    cli.add_argument('--seed', type=int)
    cli.add_argument('--check-only', action='store_true')
    cli.add_argument('--artifacts', type=Path)
    cli.add_argument('--report', type=Path)
    cli.add_argument('--official-ffmpeg', type=Path)
    cli.add_argument('--git-ffmpeg', type=Path)
    cli.add_argument('--sample', type=Path, help='FATE mpegaudio/extra_overread.mp3')
    args = cli.parse_args()
    schedule = json.loads((history.HERE / 'original-schedule.json').read_text())
    cells = tuple(schedule['media']) if args.study == 'media' else SHAPES[args.study]
    if args.list:
        print('\n'.join(cells)); return
    quickest = ('pam/gray255/clang-speed',) if args.study == 'media' else cells[:1]
    chosen = args.cell or (cells if args.full else quickest)
    if set(chosen) - set(cells):
        cli.error('unknown cell: ' + ', '.join(sorted(set(chosen) - set(cells))))
    roles = ('parent',) if args.study == 'mechanisms' and not args.conformance else history.ROLES
    tools = history.products(args.repo, args.cache.resolve(), args.packet.resolve() if args.packet else None, args.lake, roles)
    with tempfile.TemporaryDirectory(prefix='vive-page-cursors-') as tmp:
        out = (args.artifacts or Path(tmp)).resolve(); out.mkdir(parents=True, exist_ok=True)
        if args.study == 'media':
            import media
            products, observe, notes = media.build(out, tools, args, chosen)
        else:
            driver, products, notes = pages.build(args.study, out, tools, args, chosen)
            observe = lambda cell, role, reps: page_observation(driver, cell, products[cell][role], reps)
        if args.conformance:
            import conformance
            notes['conformance'] = conformance.run(out / 'conformance', tools, args.cc, args.gcc)
        checks = {cell: {role: observe(cell, role, 1).get('accept', True) for role in arms} for cell, arms in products.items()}
        blocks = args.blocks if args.blocks is not None else BLOCKS[args.study] if args.full else 2
        seed = args.seed if args.seed is not None else SEEDS[args.study]
        tasks = [(cell, i, order) for cell in chosen for i, order in enumerate(orders(tuple(products[cell]), blocks))]
        random.Random(seed).shuffle(tasks)
        rows = []
        if not args.check_only:
            for cell, block, order in tasks:
                n = schedule['media'][cell] if args.study == 'media' else schedule['pages'][cell.split('/')[-1]]
                reps = args.repeats if args.repeats is not None else n if args.full else max(1, n // 16)
                rows.append(dict(cell=cell, block=block, order=order, observations={r: observe(cell, r, reps) for r in order}))
        result = dict(study=args.study, issuers={'parent': history.PARENT, 'broad': 'original ungated cursor lowering',
                      'selected': history.SELECTED}, workload=history.PUBLIC, seed=seed, blocks=0 if args.check_only else blocks,
                      checks=checks, build=notes, summary=summarize(rows), observations=rows, timed_children=sum(len(r['order']) for r in rows))
        text = json.dumps(result, indent=2) + '\n'
        if args.report:
            args.report.write_text(text)
        else:
            print(text, end='')

if __name__ == '__main__':
    main()
