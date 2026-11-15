"""Print the saved paired observations as TSV; no compiler or Linux host is needed."""
import argparse
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run import ARMS, read, summarize


def observations(case):
    builds = read(case / 'builds.json')
    yield 'publish', '-', '-', builds, 'publisher_ns', 1
    yield 'compile/link', '-', '-', builds, 'cc_ns', 1
    yield 'startup', '-', '-', read(case / 'startup.json'), 'ns', 1
    for path in sorted(case.glob('*.json')):
        if path.name in ('products.json', 'builds.json', 'startup.json'):
            continue
        work = read(path)
        data = work['data']
        route = 'range' if data['name'].endswith('.queries') else ['pointer', 'window'][work['route']]
        yield 'first work', data['name'], route, work['cold'], 'work_ns', data['calls']
        yield 'steady work', data['name'], route, work['samples'], 'work_ns', data['calls'] * work['rounds']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('campaigns', type=Path, nargs='+')
    parser.add_argument('--root', type=Path)
    args = parser.parse_args()
    root = args.root.resolve() if args.root else Path(__file__).resolve().parents[4]
    sys.path.insert(0, str(root))
    from benchmarks.measure import median_interval
    table = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    table.writerow(['seed', 'compiler', 'opt', 'group', 'clock', 'input', 'entry', 'ns unit',
                    'stock', 'LTO', 'paired LTO/stock', '95% low', '95% high', 'pairs', 'units/block'])
    for campaign in args.campaigns:
        seed = read(campaign / 'conditions.json')['seed']
        for relative in read(campaign / 'summary.json'):
            compiler, group, optimization = relative.split('/')
            for name, data, route, rows, key, units in observations(campaign / relative):
                timing = summarize(rows, key, median_interval)
                ns = [round(timing[a + '_ns'] / units, 3) for a in ARMS]
                low, high = timing['paired_ratio_95'] or (None, None)
                ratio = timing['paired_ratio']
                table.writerow([seed, compiler, optimization, group, name, data, route,
                                'call' if data != '-' else 'operation', *ns, round(ratio, 5),
                                round(low, 5) if low else '', round(high, 5) if high else '',
                                len(rows), units])


if __name__ == '__main__':
    main()
