import os
from pathlib import Path
import random
import resource
from statistics import median
import subprocess
import time
from model import MASK


def busy(cpu):
    if cpu is None: return None
    line = next(l for l in Path("/proc/stat").read_text().splitlines() if l.startswith(f"cpu{cpu} "))
    values = list(map(int, line.split()[1:]))
    return sum(values[i] for i in (0, 1, 2, 5, 6, 7))


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def observe(args, executable, case, calls, gold):
    start_busy, start_cpu = busy(args.sibling), child_cpu()
    start = time.monotonic_ns()
    proc = subprocess.Popen([executable, *map(str, case), str(calls)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    output, errors = proc.communicate()
    wall = time.monotonic_ns() - start
    cpu = round((child_cpu() - start_cpu) * 1e9)
    end_busy = busy(args.sibling)
    if proc.returncode or errors: raise RuntimeError((executable, proc.returncode, errors[-700:]))
    checksum, elapsed = map(int, output.split())
    if checksum != (gold * calls & MASK) or elapsed <= 0: raise RuntimeError((executable, case, checksum, gold))
    return {"calls": calls, "digest_sum": checksum, "region_ns": elapsed, "child_cpu_ns": cpu,
            "child_wall_ns": wall, "cpu_wall": cpu / wall, "sibling_before": start_busy,
            "sibling_after": end_busy, "sibling_ticks": end_busy - start_busy if start_busy is not None else 0}


def measure(args, original, cases, programs, batches, cohort):
    arms = list(programs[cases[0]][original["config"]["layouts"][0]])
    rng = random.Random(args.seed)
    rng.shuffle(arms)
    jobs = [(i, layout, block) for i in cases for layout in original["config"]["layouts"] for block in range(args.blocks)]
    rng.shuffle(jobs)
    rows, groups = [], []
    cursor = 0
    while cursor < len(jobs):
        index, layout, block = jobs[cursor]
        label = original["config"]["labels"][index]
        case = original["config"]["case_args"][index]
        shift = block % len(arms)
        order = arms[shift:] + arms[:shift]
        if block // len(arms) % 2: order = order[::-1]
        if cohort in ("historical", "recovered"):
            original_order = original["protocol"]["orders"][block % len(original["protocol"]["orders"])]
            order = ["historical" if arm == "vive" else "rust" for arm in original_order]
        calls = max(1, batches[index, layout] // args.batch_divisor)
        observations = []
        for role in order:
            row = observe(args, programs[index][layout][role], case, calls, int(original["digests"][str(index)]))
            observations.append(dict(row, arm=role, index=index, label=label, layout=layout, block=block, attempt=cursor))
        accepted = all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in observations)
        groups.append(dict(index=index, layout=layout, block=block, attempt=cursor, order=order, accepted=accepted))
        for row in observations: row["accepted"] = accepted
        rows.extend(observations)
        if not accepted:
            jobs.append((index, layout, block))
            if len(jobs) > 30 * args.blocks * len(cases) * len(original["config"]["layouts"]):
                raise RuntimeError("The requested physical CPU did not admit the sort pairs")
        cursor += 1
    times, by_case = {}, {}
    for row in rows:
        if row["accepted"]: times.setdefault((row["index"], row["layout"], row["block"]), {})[row["arm"]] = row["region_ns"] / row["calls"]
    for (i, layout, block), entries in times.items():
        for role, value in entries.items():
            item = by_case.setdefault((i, layout, role), ([], [], []))
            item[0].append(value)
            item[1].append(value / entries["rust"])
            if "cpp" in entries: item[2].append(value / entries["cpp"])
    medians = [{"index": i, "label": original["config"]["labels"][i], "layout": layout, "arm": role,
                "median_region_ns": median(v[0]), "paired_vs_rust": median(v[1]),
                "paired_vs_cpp": median(v[2]) if v[2] else None} for (i, layout, role), v in sorted(by_case.items())]
    return {"cohort": cohort, "groups": groups, "rows": rows, "medians": medians}
