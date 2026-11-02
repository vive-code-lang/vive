"""Compare registered BMP packet reads and complete FFprobe processes across three builds."""
import argparse
import itertools
import json
import os
from pathlib import Path
import random
import resource
import statistics
import subprocess
import time

from transaction_check import compile_client


def sibling_ticks(cpu):
    row = next(line for line in Path("/proc/stat").read_text().splitlines() if line.startswith(f"cpu{cpu} "))
    times = list(map(int, row.split()[1:9]))
    return sum(times), times[3] + times[4]


def process(argv, data=None):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    child = subprocess.Popen(argv, stdin=subprocess.PIPE if data is not None else subprocess.DEVNULL,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out, err = child.communicate(data)
    wall = time.monotonic_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    assert child.returncode == 0 and not err, (argv, err)
    cpu = round((after.ru_utime - before.ru_utime + after.ru_stime - before.ru_stime) * 1e9)
    return child.pid, cpu, wall, out


def observation(case, program, resident, image, sequence, data):
    if isinstance(case, int):
        pid, _, outer, out = process([resident, "bmp_pipe", image, str(case), "240000"])
        cpu, wall, count, size, check = map(int, out.split())
        return dict(pid=pid, cpu=cpu, wall=wall, outer=outer, operations=count, value=[size, check])
    stdin = case == "ffprobe-stdin"
    opts = ["-v", "error", "-f", "bmp_pipe", "-fflags", "+noparse+nofillin", "-frame_size", str(image.stat().st_size),
            "-i", "pipe:0" if stdin else sequence, "-show_entries", "packet=size,flags", "-of", "csv=p=0"]
    runs = [process([program, *opts], data if stdin else None) for _ in range(6)]
    assert len({run[3] for run in runs}) == 1 and len(runs[0][3].splitlines()) == 192
    return dict(cpu=sum(r[1] for r in runs), wall=sum(r[2] for r in runs), operations=len(runs),
                processes=[r[:3] for r in runs], value=runs[0][3].decode().splitlines())


def measure(args):
    os.sched_setaffinity(0, {args.cpu})
    args.work.mkdir(parents=True, exist_ok=True)
    builds = {key: getattr(args, key) for key in ("stock", "before", "vive")}
    for arm, build in builds.items():
        compile_client(build, "transaction_bench.c", args.work / arm, optimization="-O3")
    data = args.image.read_bytes() * 192
    sequence = args.work / "sequence.bmp"
    sequence.write_bytes(data)
    rng = random.Random(729)
    results, summary = {}, {}
    for case in (32, 4096, args.image.stat().st_size, "ffprobe-file", "ffprobe-stdin"):
        def run(arm):
            return observation(case, builds[arm] / "ffprobe", args.work / arm, args.image, sequence, data)
        for arm in builds:
            run(arm)
        order = list(itertools.permutations(builds)) * args.rounds
        rng.shuffle(order)
        kept, records = [], []
        while len(kept) < len(order):
            if len(records) >= len(order) * 7:
                raise RuntimeError(f"SMT sibling {args.sibling} stayed busy for {case}")
            seq = order[len(kept)]
            a, idle_a = sibling_ticks(args.sibling)
            group = {arm: run(arm) for arm in seq}
            b, idle_b = sibling_ticks(args.sibling)
            total, busy = b - a, b - a - (idle_b - idle_a)
            assert len({json.dumps(r["value"]) for r in group.values()}) == 1
            for row in group.values():
                if isinstance(case, str):
                    row["value"] = [len(row["value"]), row["value"][0], row["value"][-1]]
            accepted = total > 0 and busy <= .05 * total
            records.append(dict(order=seq, sibling_ticks=total, sibling_busy=busy, accepted=accepted, arms=group))
            if accepted:
                kept.append(group)
        cell = {}
        for metric in ("cpu", "wall"):
            cell[metric] = {}
            for arm in builds:
                ns = [g[arm][metric] / g[arm]["operations"] for g in kept]
                ratios = [g[arm][metric] / g["stock"][metric] for g in kept]
                q1, _, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
                cell[metric][arm] = dict(ns_per_operation=statistics.median(ns), vs_stock=statistics.median(ratios),
                                         ratio_iqr=[q1, q3], vs_before=statistics.median(g[arm][metric] / g["before"][metric] for g in kept))
        results[str(case)] = records
        summary[str(case)] = dict(groups=len(kept), attempts=len(records), **cell)
        (args.work / "groups.json").write_text(json.dumps(results) + "\n")
        (args.work / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
        print(case, len(kept), len(records), cell["cpu"]["vive"], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "before", "vive", "image", "work"):
        p.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    for name in ("cpu", "sibling"):
        p.add_argument("--" + name, type=int, required=True)
    p.add_argument("--rounds", type=int, default=5)
    measure(p.parse_args())
