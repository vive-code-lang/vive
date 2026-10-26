"""Compare complete reference CLI requests, including parsing, checking and execution."""
import argparse
import csv
import os
from pathlib import Path
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / 'scaling'))
from run import measure


def main(args):
    os.sched_setaffinity(0, {args.cpu})
    weave = HERE / 'weave.vive'
    stable = CORE / 'bench/algorithms/stable.vive'
    cases = {
        'weave32': [weave, 'run', 32, 1, 11, 18, 32],
        'weave1024': [weave, 'run', 1024, 17, 460, 611, 1024],
        'weave4096': [weave, 'run', 4096, 17, 2045, 2201, 4096],
        'ordered128': [stable, 'stable_run', 128, 0],
        'mixed128': [stable, 'stable_run', 128, 1],
        'mixed512': [stable, 'stable_run', 512, 1],
        'grow-deny': [CORE / 'bench/storage-growth/grow.vive', 'grow', 91, '--deny-allocation', 4],
    }
    methods = [('parent', args.parent), ('candidate', args.candidate)]
    commands = {name: ['reference', *map(str, cmd), '--fuel', '10000000'] for name, cmd in cases.items()}
    for cmd in commands.values():
        a, b = [subprocess.check_output([compiler, *cmd]) for _, compiler in methods]
        assert a == b, (cmd, a, b)

    rng = random.Random(401634)
    with args.out.open('w', buffering=1) as handle:
        rows = csv.writer(handle, delimiter='\t', lineterminator='\n')
        rows.writerow(['block', 'case', 'position', 'method', 'cpu', 'wall_ms', 'cpu_ms', 'peak_mib'])
        for block in range(24):
            for label in rng.sample(list(commands), len(commands)):
                for pos, (method, compiler) in enumerate(methods if block % 2 == 0 else methods[::-1]):
                    status, wall, cpu, peak = measure([compiler, *commands[label]])
                    assert status == 0, (label, method)
                    rows.writerow([block, label, pos, method, args.cpu, wall, cpu, peak])


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('parent', 'candidate', 'out'):
        p.add_argument('--' + name, type=Path, required=True)
    p.add_argument('--cpu', type=int, required=True)
    main(p.parse_args())
