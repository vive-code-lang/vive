"""Observe the original marked registered callback and its thread/sibling-admitted clock."""
import itertools
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys

from .products import PRIMARY, ROOT

sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval


def ticks(cpu):
    row = next(r for r in Path("/proc/stat").read_text().splitlines() if r.startswith(f"cpu{cpu} "))
    user, nice, system, idle, wait, irq, soft, steal = map(int, row.split()[1:9])
    return user + nice + system + irq + soft + steal, idle + wait


def sibling_for(cpu):
    text = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    siblings = set()
    for group in text.split(","):
        limits = list(map(int, group.split("-")))
        siblings.update(range(limits[0], limits[-1] + 1))
    return next(iter(siblings - {cpu}), None)


def wire(argv):
    return list(map(int, subprocess.check_output(argv).split()))


def clock(exe, repeats, movies, sibling, original):
    before = ticks(sibling) if sibling is not None else (0, 0)
    wall, cpu, *output = wire([exe, str(repeats), *movies])
    after = ticks(sibling) if sibling is not None else (0, 0)
    busy, idle = after[0] - before[0], after[1] - before[1]
    admitted = cpu >= (.995 if original else .98) * wall and busy == 0 and (not original or idle >= 1)
    return {"wall_ns": wall, "cpu_ns": cpu, "wire": output, "ns_per_header": wall / output[1],
            "sibling_busy": busy, "sibling_idle": idle, "admitted": admitted}


def elapsed(args, root, movies, repeats, roles, rng, sibling):
    count = args.blocks or (6 if args.original else 3)
    orders = list(itertools.permutations(roles)) if len(roles) == 3 else [tuple(rng.sample(roles, len(roles))) for _ in range(count)]
    rng.shuffle(orders)
    accepted, attempts = [], []
    for i in range(max(72, count * 12)):
        order = orders[len(accepted) % len(orders)]
        rows = {role: clock(root / role / "clock", repeats, movies, sibling, args.original) for role in order}
        if len({tuple(row["wire"]) for row in rows.values()}) != 1:
            raise ValueError(("clock outputs", rows))
        eligible = all(row["admitted"] for row in rows.values())
        attempts.append({"order": order, "accepted": eligible, "arms": rows})
        if eligible:
            accepted.append(rows)
            if len(accepted) == count:
                break
    if len(accepted) != count:
        raise RuntimeError(f"only {len(accepted)}/{count} quiet clock blocks; park the SMT sibling and retry")
    pairs = {}
    for a, b in itertools.combinations(roles, 2):
        ratios = [r[a]["wall_ns"] / r[b]["wall_ns"] for r in accepted]
        pairs[a + "/" + b] = {"median": statistics.median(ratios), "interval95": median_interval(ratios)}
    return {"attempts": attempts, "accepted": len(accepted), "paired": pairs}


def observe(args, valid, frozen, historical):
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    sibling = args.sibling if args.sibling is not None else sibling_for(cpu)
    if args.original and args.events in ("time", "all") and sibling is None:
        raise ValueError("the original clock requires a parked SMT sibling; use the bounded selector on single-threaded CPUs")
    groups = {"r210": [p for p in valid if p.stem == "r210-source"], "fate": [p for p in valid if p.stem != "r210-source"]}
    rng = random.Random(args.seed)
    result = {"cpu": cpu, "sibling": sibling, "instructions": {}, "time": {}}
    contexts = [c for c in args.contexts if c in PRIMARY]
    all_marks = args.original or args.full or args.events == "instructions"
    for context in contexts:
        root = args.build / "issued" / context
        for group, movies in groups.items():
            key = context + "/" + group
            selected_mark = all_marks or (context == contexts[0] and group == "r210")
            if args.events in ("instructions", "all") and selected_mark:
                rows = {}
                count = 16 if args.original else 2
                for role in ("stock", "external", "local", "grouped", *frozen):
                    profile = root / role / (group + ".cg")
                    output = wire(["valgrind", "--quiet", "--tool=callgrind", "--instr-atstart=no",
                                   "--callgrind-out-file=" + str(profile), root / role / "profile", str(count), *movies])
                    ir = int(next(line.split()[1] for line in profile.read_text().splitlines() if line.startswith("totals:")))
                    if ir <= 0 or (rows and output != rows["stock"]["wire"]):
                        raise ValueError((key, role, output, ir))
                    if args.original and role in historical[key] and output != historical[key][role]["wire"]:
                        raise ValueError(("original marked output", key, role, output))
                    rows[role] = {"guest_instructions": ir, "wire": output, "repeats": count,
                                  "original_instructions": historical[key].get(role, {}).get("Ir") if args.original else None}
                result["instructions"][key] = rows
            if args.events in ("time", "all"):
                count = (262144 if group == "r210" else 4096) if args.original else (32768 if group == "r210" else 512)
                roles = {"original": ["stock", "grouped", "local"]}
                if frozen:
                    roles["frozen"] = ["stock", *frozen]
                result["time"][key] = {family: elapsed(args, root, movies, count, arms, rng, sibling)
                                       for family, arms in roles.items()}
    return result
