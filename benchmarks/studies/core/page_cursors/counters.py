#!/usr/bin/env python3
"""Profile complete conversions using the actual stock objects and the historical C interventions."""
import argparse
import filecmp
import json
from pathlib import Path
import subprocess

from history import HERE


def count(driver, image, symbol, cell, n, out, valgrind):
    prefix = out / (cell + '-' + image.stem + '-' + str(n) + '.cg')
    command = [valgrind, '--tool=callgrind', '--instr-atstart=no', '--cache-sim=no', '--branch-sim=no',
               '--callgrind-out-file=' + str(prefix), '--log-file=' + str(prefix) + '.log', driver,
               HERE / 'tapes' / (cell + '.bin'), str(n), image, symbol]
    witness = json.loads(subprocess.check_output(command)); marked = Path(str(prefix) + '.1')
    with marked.open() as f:
        totals = {line.split(':', 1)[0]: line.split(':', 1)[1].strip() for line in f if line.startswith(('desc: Trigger:', 'events:', 'totals:'))}
    if 'mixed endian page conversions' not in totals['desc'] or totals['events'] != 'Ir':
        raise ValueError(f'unexpected marked region in {marked}')
    return dict(repetitions=n, guest_instructions=int(totals['totals']), accept=witness['accept'])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--build', type=Path, required=True, help='Native bench build containing mixed_endian_page')
    cli.add_argument('--pages', type=Path, help='The original page receiver artifact directory')
    cli.add_argument('--mechanisms', type=Path, help='The C-only receiver artifact directory')
    cli.add_argument('--cc', default='clang'); cli.add_argument('--valgrind', default='valgrind')
    cli.add_argument('--cell', action='append'); cli.add_argument('--out', type=Path, required=True)
    args = cli.parse_args(); out = args.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    directory = args.build.resolve() / 'native/mixed_endian_page'; driver = out / 'driver'
    subprocess.run([args.cc, '-O2', '-DVIVE_PAGE_CALLGRIND', HERE / 'page_driver.c', '-ldl', '-o', driver], check=True)
    products = {}; stocks = ('before', 'after', 'cpp', 'rust')
    for role in stocks:
        image = out / ('stock-' + role + '.so'); image.symlink_to(directory / (role + '.so'))
        products['stock-' + role] = image, ('vive_copy_page' if role in ('cpp', 'rust') else 'vive_bench_mixed_endian_page')
    for folder, names, prefix in ((args.pages, ('parent', 'broad', 'selected', 'parent-common', 'broad-common', 'tuned'), 'historical'),
                                  (args.mechanisms, ('base', 'count', 'promoted', 'both', 'fast', 'fastcount'), 'manual')):
        if folder:
            for name in names:
                image = out / (prefix + '-' + name + '.so'); image.symlink_to((folder / (name + '.so')).resolve())
                products[prefix + '-' + name] = image, 'vive_copy_page'
    result = {}
    for cell in args.cell or ('wide-page', 'partial-dst', 'full-page', 'one'):
        calls = 128 if cell == 'one' else 2
        result[cell] = {}
        for role, (image, symbol) in products.items():
            first, second = (count(driver, image, symbol, cell, n, out, args.valgrind) for n in (calls, calls * 2))
            result[cell][role] = dict(observations=[first, second], instructions_per_conversion=(second['guest_instructions'] - first['guest_instructions']) / calls)
    for role in ('before', 'after'):
        subprocess.run(['objcopy', '--only-section=.text', '-O', 'binary', directory / (role + '.o'), out / (role + '.text')], check=True)
    (out / 'report.json').write_text(json.dumps(dict(stock_text_equal=filecmp.cmp(out / 'before.text', out / 'after.text', shallow=False), stock_objects_equal=filecmp.cmp(directory / 'before.o', directory / 'after.o', shallow=False),
                                                   metric='slope of marked Callgrind Ir over complete checked conversions', cells=result), indent=2) + '\n')

if __name__ == '__main__':
    main()
