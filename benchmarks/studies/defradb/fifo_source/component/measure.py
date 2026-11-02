"""Compare the bounded slow-scan component using the same cloned Rust documents."""
import argparse
from collections import deque
from itertools import product
import json
import math
import os
from pathlib import Path
import random
import statistics
import subprocess
import time

MASK = (1 << 64) - 1
ARMS = ('rust', 'cpp', 'composed', 'window')
WIDTHS = (1, 2, 65, 1025)


def digest(n, width):
    tail = deque(range(n), maxlen=width)
    earlier = len(tail) >= width
    if earlier:
        tail.popleft()
    h = 7 + int(earlier)
    for i in tail:
        for word in (*f'row-{i:08x}'.encode(), i, i ^ 90, i * 33, 4):
            h = (33 * h + word) & MASK
    return h


def run(args):
    args.out.mkdir()
    raw = (args.out / 'children.jsonl').open('x')
    timings = {}
    def sample(stage, arm, n, width, repeats, block, position):
        argv = [str(args.exe), arm, str(n), str(width), str(repeats)]
        start = time.time_ns()
        child = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        affinity = sorted(os.sched_getaffinity(child.pid))
        out, err = child.communicate()
        print(json.dumps(dict(stage=stage, arm=arm, n=n, width=width, repeats=repeats, block=block,
                              position=position, argv=argv, pid=child.pid, affinity=affinity, start_ns=start,
                              end_ns=time.time_ns(), status=child.returncode, stdout=out, stderr=err)),
              file=raw, flush=True)
        assert child.returncode == 0 and not err, (argv, out, err)
        elapsed, value = map(int, out.split())
        assert value == repeats * digest(n, width) & MASK, (argv, value, digest(n, width))
        return elapsed

    if args.check_only:
        for arm, n, width in product(ARMS, (0, 1, 2, 5, 65, 257, 1025), WIDTHS):
            sample('check', arm, n, width, 1, None, None)
        return
    os.sched_setaffinity(0, {args.cpu})
    n = 4096
    repeats = {}
    for width in WIDTHS:
        pilot = [sample('pilot', arm, n, width, 16, 0, i) for i, arm in enumerate(ARMS)]
        initial = max(1, math.ceil(16 * 180e6 / min(pilot)))
        pilot = [sample('pilot', arm, n, width, initial, 1, i) for i, arm in enumerate(reversed(ARMS))]
        repeats[width] = max(1, math.ceil(initial * 180e6 / min(pilot)))
    rng = random.Random(7616)
    # The balanced Latin square places each arm at every position and after
    # every other arm exactly once in each four-block group.
    orders = [(0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1)]
    for group in range(3):
        schedule = list(product(WIDTHS, enumerate(orders)))
        rng.shuffle(schedule)
        for width, (offset, order) in schedule:
            block = 4 * group + offset
            for pos, index in enumerate(order):
                arm = ARMS[index]
                timings[width, block, arm] = sample('full', arm, n, width, repeats[width], block, pos)
    with (args.out / 'ratios.tsv').open('x') as f:
        print('width\tcontrol\tq25\tmedian\tq75', file=f)
        for width, control in product(WIDTHS, ARMS[:-1]):
            ratios = [timings[width, b, 'window'] / timings[width, b, control] for b in range(12)]
            cuts = statistics.quantiles(ratios, n=4, method='inclusive')
            print(width, control, *[f'{x:.4f}' for x in cuts], sep='\t', file=f)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--cpu', type=int, default=32)
    parser.add_argument('--check-only', action='store_true')
    run(parser.parse_args())
