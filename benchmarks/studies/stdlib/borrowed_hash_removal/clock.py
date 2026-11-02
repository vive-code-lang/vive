"""Pair native elapsed times for the same prepared removal region used by Callgrind."""

from collections import defaultdict
import math
import os
import random
import statistics
import subprocess

from benchmarks.studies.stdlib.child_clock import busy


def observe(executable, n, shape, calls, sibling):
    ticks = busy(sibling)
    process = subprocess.Popen([executable, str(n), str(shape), str(calls)],
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               env=os.environ | {"LD_BIND_NOW": "1"})
    stdout, stderr = process.communicate()
    if process.returncode:
        raise RuntimeError(f"{executable} exited {process.returncode}: {stderr}")
    complete, wall, cpu = map(int, stdout.split())
    if complete != calls or min(wall, cpu) <= 0:
        raise ValueError(f"invalid complete batch count or elapsed interval: {stdout}")
    return {"pid": process.pid, "batches": calls, "marked_wall_ns": wall,
            "marked_cpu_ns": cpu, "sibling_ticks": busy(sibling) - ticks if sibling is not None else 0}


def paired(args, cases, products):
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    programs = {role: path.with_name("clock") for role, path in products.items()}
    rng = random.Random(args.seed)
    pilots, plans = {}, []
    for n, shape in cases:
        key = f"{n}-shape-{shape}"
        pilot = {role: observe(program, n, shape, 16, args.sibling) for role, program in programs.items()}
        per_batch = min(row["marked_wall_ns"] / 16 for row in pilot.values())
        calls = min(100000, max(2, math.ceil(args.target_ms * 1e6 / per_batch)))
        pilots[key] = {"calls": calls, "samples": pilot}
        order = list(programs)
        rng.shuffle(order)
        for block in range(args.blocks):
            rotation = order[block % 4:] + order[:block % 4]
            plans.append((n, shape, key, block, rotation[::-1] if block // 4 % 2 else rotation))
    rng.shuffle(plans)
    observations, ratios = [], defaultdict(lambda: defaultdict(list))
    for n, shape, key, block, order in plans:
        for attempt in range(24):
            arms = {role: observe(programs[role], n, shape, pilots[key]["calls"], args.sibling) for role in order}
            accepted = all(not arm["sibling_ticks"] for arm in arms.values())
            observations.append({"case": key, "block": block, "attempt": attempt, "order": order,
                                 "accepted": accepted, "arms": arms})
            if accepted:
                for role in ("before", "cpp", "rust"):
                    ratios[key][role].append(arms["after"]["marked_wall_ns"] / arms[role]["marked_wall_ns"])
                break
        else:
            raise RuntimeError(f"busy sibling for all attempts at {key}, block {block}")
    return {"collection": args.collection, "edition": "frozen", "seed": args.seed, "blocks": args.blocks,
            "target_ms": args.target_ms, "cpu": args.cpu, "sibling": args.sibling,
            "pilots": pilots, "observations": observations,
            "after_over_control": {case: {arm: statistics.median(rows) for arm, rows in values.items()}
                                   for case, values in ratios.items()}}
