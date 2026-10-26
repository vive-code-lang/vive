"""Qualify and time complete stock, checked and hand-written serial recode commands."""
import argparse
import csv
from datetime import datetime, timezone
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import sys
import time

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from results.recode.bench import BLOCKS, SEED, command, execute, qualify

WORKLOADS = ("medium", "large")
ARMS = ("stock", "vive", "c")
PAIRS = (("vive", "c"), ("c", "stock"), ("vive", "stock"))


def media(stock, pairs, fixtures, dest, env):
    outcomes = {}
    for v in ("vive", "c"):
        outcomes[v] = qualify(stock, pairs / "public" / v / "vive-ffmpeg",
                              pairs / "diagnostic" / v / "vive-ffmpeg", fixtures, dest / v, env)
    assert outcomes["vive"] == outcomes["c"]
    (dest / "gate.json").write_text(json.dumps(outcomes["c"], indent=2) + "\n")


def timed(commands, env, workloads=WORKLOADS, arms=ARMS):
    rng = random.Random(SEED)
    for _ in range(2):
        warm = list(commands.values())
        rng.shuffle(warm)
        for cmd in warm:
            execute(cmd, env)
    orders = {}
    permutations_by_arm = list(permutations(arms))
    assert BLOCKS % len(permutations_by_arm) == 0
    for name in workloads:
        orders[name] = permutations_by_arm * (BLOCKS // len(permutations_by_arm))
        rng.shuffle(orders[name])
    rows = []
    for block in range(BLOCKS):
        names = list(workloads)
        rng.shuffle(names)
        for name in names:
            for position, arm in enumerate(orders[name][block], 1):
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
                start = time.perf_counter_ns()
                execute(commands[name, arm], env)
                wall = time.perf_counter_ns() - start
                after = resource.getrusage(resource.RUSAGE_CHILDREN)
                rows.append({"block": block + 1, "workload": name, "position": position, "arm": arm,
                             "wall_ns": wall, "child_user_ns": round((after.ru_utime - before.ru_utime) * 1e9),
                             "child_sys_ns": round((after.ru_stime - before.ru_stime) * 1e9)})
    return rows


def summary(rows, workloads=WORKLOADS, arms=ARMS, pairs=PAIRS):
    result = {}
    for name in workloads:
        sample = [r for r in rows if r["workload"] == name]
        out = result[name] = {"medians_ms": {}, "wall_ratios": {}}
        for arm in arms:
            group = [r for r in sample if r["arm"] == arm]
            out["medians_ms"][arm] = {
                "wall": statistics.median(r["wall_ns"] for r in group) / 1e6,
                "child_cpu": statistics.median(r["child_user_ns"] + r["child_sys_ns"] for r in group) / 1e6}
        for left, right in pairs:
            by_order = {}
            for block in range(1, BLOCKS + 1):
                block_rows = [r for r in sample if r["block"] == block]
                values = {r["arm"]: r["wall_ns"] for r in block_rows}
                order = ",".join(r["arm"] for r in block_rows)
                by_order.setdefault(order, []).append(values[left] / values[right])
            permutations_per_workload = len(list(permutations(arms)))
            assert len(by_order) == permutations_per_workload
            assert all(len(g) == BLOCKS // permutations_per_workload for g in by_order.values())
            ratios = [v for group in by_order.values() for v in group]
            rng = random.Random(SEED + 1)
            boot = [statistics.median([v for group in by_order.values() for v in rng.choices(group, k=len(group))])
                    for _ in range(10000)]
            bounds = statistics.quantiles(boot, n=40, method="inclusive")
            quartiles = statistics.quantiles(ratios, n=4, method="inclusive")
            out["wall_ratios"][left + "/" + right] = {
                "median": statistics.median(ratios), "iqr": [quartiles[0], quartiles[2]], "bootstrap_95": [bounds[0], bounds[-1]],
                "below_one": sum(r < 1 for r in ratios),
                "median_by_order": {order: statistics.median(g) for order, g in by_order.items()}}
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for flag in ("stock", "pairs", "fixtures", "qualification"):
        p.add_argument("--" + flag, type=Path, required=True)
    p.add_argument("--measure", type=Path, help="write raw TSV and summary JSON after a successful qualification")
    a = p.parse_args()
    stock, pairs, fixtures = a.stock.resolve(), a.pairs.resolve(), a.fixtures.resolve()
    env = {k: v for k, v in os.environ.items() if not k.startswith(("VIVE_", "ASAN_", "UBSAN_"))}
    if a.measure is None:
        a.qualification.mkdir(parents=True, exist_ok=False)
        media(stock, pairs, fixtures, a.qualification, env)
    else:
        gate = json.loads((a.qualification / "gate.json").read_text())
        assert all(name in gate for name in WORKLOADS)
        programs = {"stock": stock, **{v: pairs / "public" / v / "vive-ffmpeg" for v in ("vive", "c")}}
        cmds = {(n, v): command(exe, fixtures / (n + ".mkv")) for n in WORKLOADS for v, exe in programs.items()}
        started = datetime.now(timezone.utc).isoformat()
        rows = timed(cmds, env)
        finished = datetime.now(timezone.utc).isoformat()
        with a.measure.with_suffix(".tsv").open("x") as stream:
            table = csv.DictWriter(stream, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
            table.writeheader()
            table.writerows(rows)
        data = {"started_utc": started, "finished_utc": finished, "system": platform.platform(),
                "workloads": WORKLOADS, "seed": SEED, "warmups_per_arm_per_workload": 2, "blocks": BLOCKS,
                "commands": {n: {v: list(map(str, cmds[n, v])) for v in ARMS} for n in WORKLOADS},
                "summary": summary(rows)}
        a.measure.write_text(json.dumps(data, indent=2) + "\n")
        print(json.dumps(data["summary"], indent=2))
