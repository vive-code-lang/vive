"""Compare nativeC compile latency and peak RSS in paired, alternating order."""
import argparse
import csv
import os
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
BENCH = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / 'scaling'))
from run import measure


def requests(ports):
    exports = (
        ('weave', HERE / 'interleave.vive', 'run'),
        ('clamped_weave', HERE.parent / 'call-bounds/weave.vive', 'run'),
        ('range_walk', HERE / 'walk.vive', 'run'),
        ('split', HERE / 'split.vive', 'run'),
        ('window_walk', HERE.parent / 'span-window/walk.vive', 'run'),
        ('search_run', BENCH / 'algorithms/search.vive', 'search_run'),
        ('search_slice', BENCH / 'algorithms/search.vive', 'search_slice'),
        ('stable', BENCH / 'algorithms/stable.vive', 'stable_run'),
        ('heap', BENCH / 'algorithms/heap.vive', 'heap_run'),
        ('owned_map', BENCH / 'owned-collections/map.vive', 'map_run'),
        ('owned_set', BENCH / 'owned-collections/set.vive', 'set_run'),
        ('query_limit', ports / 'limit/native.vive', 'limit_export'),
        ('query_cursor', ports / 'cursor/native.vive', 'backward_next_export'),
    )
    cases = {label: ['export', source, proc, 'vive_check'] for label, source, proc in exports}
    cases['core_walk'] = [BENCH / 'ordinary/walk.vive']
    return cases


def main(args):
    os.sched_setaffinity(0, {args.cpu})
    rng = random.Random(173733)
    cases = requests(args.ports)
    for label, source, entry in args.export:
        cases[label] = ['export', source, entry, 'vive_check']
    methods = [('parent', args.parent), ('candidate', args.candidate)]
    for cmd in cases.values():
        for _, compiler in methods:
            status, *_ = measure([compiler, *cmd])
            assert status == 0, cmd
    with args.out.open('w', buffering=1) as out:
        rows = csv.writer(out, delimiter='\t', lineterminator='\n')
        rows.writerow(('trial', 'case', 'position', 'compiler', 'cpu', 'wall_ms', 'cpu_ms', 'peak_mib'))
        for trial in range(24):
            for label in rng.sample(list(cases), len(cases)):
                for pos, (method, compiler) in enumerate(methods if trial % 2 == 0 else methods[::-1]):
                    status, wall, cpu, peak = measure([compiler, *cases[label]])
                    assert status == 0, (label, method)
                    rows.writerow((trial, label, pos, method, args.cpu, wall, cpu, peak))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('parent', 'candidate', 'out'):
        p.add_argument('--' + name, required=True, type=Path)
    p.add_argument('--export', nargs=3, action='append', default=[], metavar=('CASE', 'SOURCE', 'ENTRY'),
                   help='include an additional checked export in each paired block')
    p.add_argument('--cpu', required=True, type=int)
    p.add_argument('--ports', type=Path, default=BENCH.parents[1] / 'ports/defradb')
    main(p.parse_args())
