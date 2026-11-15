"""Inspect repeated checked work and paired compile clocks from the retained export study."""
import argparse
import json
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval


def load(directory, name):
    return json.loads((directory / (name + '.json')).read_text())


def costs(directory, selected):
    workers = [w for r in load(directory, selected) for w in r['workers']]
    groups = {}
    for w in workers:
        groups.setdefault(w['origin'], []).append(w)
    observations = ('code', 'retained', 'effect', 'rewritten', 'bounds')
    for name, roots in groups.items():
        if any(any(w[key] != roots[0][key] for key in observations) for w in roots[1:]):
            raise ValueError(f'{selected}: {name} differs between roots')
    return len(workers), len(groups), sum(w['pcs'] for w in workers), sum(rows[0]['pcs'] for rows in groups.values())


def timing(cases):
    for case, requests in cases.items():
        for request, samples in requests.items():
            for metric in ('cpu', 'wall'):
                stock, candidate = ([row[arm][metric] / 1e6 for row in samples] for arm in ('stock', 'candidate'))
                paired = [c / s for s, c in zip(stock, candidate)]
                lo, hi = median_interval(paired)
                print(f'{case:6} {request:13} {metric:4} {statistics.median(stock):7.3f} {statistics.median(candidate):7.3f}'
                      f' {statistics.median(paired):6.3f} [{lo:.3f},{hi:.3f}]')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('evidence', type=Path)
    args = parser.parse_args()
    for name in ('utf8', 'search', 'media'):
        visits, distinct, instructions, unique = costs(args.evidence / 'graphs', name)
        print(f'{name}: {visits} visits, {distinct} concrete instances, {instructions} visited PCs, {unique} unique')
    for name in ('candidate', 'candidate-second'):
        print(name, 'stock and candidate ms per complete nativeC process; paired candidate/stock [95%]')
        timing(load(args.evidence / 'clocks', name))


if __name__ == '__main__':
    main()
