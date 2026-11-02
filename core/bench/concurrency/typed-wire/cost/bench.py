# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure complete handoffs in shuffled, balanced four-arm blocks."""
import argparse
import itertools
import json
from pathlib import Path
import random
import subprocess
import time

ARMS = ("vive", "rust", "cpp", "thread")
MASK = 2**64 - 1


def expected(seed, count):
    value = 0
    for _ in range(count):
        seed = (seed * 6364136223846793005 + 1442695040888963407) & MASK
        value = (value + seed) & MASK
    return value


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--cpus", required=True, help="Two logical CPUs on distinct cores")
    p.add_argument("--calls", default=128, type=int)
    p.add_argument("--arms", choices=["languages", "provider", "all"], default="all")
    p.add_argument("--quick", action="store_true", help="one balanced rotation per arm and placement")
    args = p.parse_args()
    cpu, other = args.cpus.split(",")
    placements = {"one": cpu, "two": cpu + "," + other}
    configs = {"languages": (ARMS, 2, 15064),
               "provider": (("vive", "hand"), 24, 15065),
               "all": ((*ARMS, "hand"), 1, 15066)}
    arms, repetitions, random_seed = configs[args.arms]
    rng = random.Random(random_seed)
    orders = []
    if args.quick:
        orders = [arms[offset:] + arms[:offset] for offset in range(len(arms))]
    else:
        for _ in range(repetitions):
            group = list(itertools.permutations(arms))
            rng.shuffle(group)
            orders.extend(group)
    with args.output.open("x") as log:
        for block, order in enumerate(orders):
            seed = rng.getrandbits(64)
            regions = list(placements.items())
            if block % 2:
                regions.reverse()
            for placement, affinity in regions:
                for position, arm in enumerate(order):
                    cmd = ["taskset", "-c", affinity, str(args.binary.resolve()), arm, str(args.calls), str(seed)]
                    start = time.time_ns()
                    child = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                    output, error = child.communicate(timeout=30)
                    if child.returncode:
                        raise RuntimeError(f"{cmd}: {error}")
                    wall, cpu_time, digest, voluntary, involuntary = map(int, output.split())
                    if digest != expected(seed, args.calls):
                        raise ValueError(f"incorrect returned words in {cmd}")
                    row = dict(block=block, placement=placement, position=position, arm=arm, calls=args.calls,
                               seed=seed, pid=child.pid, argv=cmd, utc_start_ns=start, utc_end_ns=time.time_ns(),
                               wall_ns=wall, cpu_ns=cpu_time, digest=digest, voluntary=voluntary,
                               involuntary=involuntary)
                    log.write(json.dumps(row) + "\n")
                    log.flush()


if __name__ == "__main__":
    main()
