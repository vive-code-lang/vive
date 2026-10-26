"""Collect 24 matched whole-command blocks after external release admission."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import time

p = argparse.ArgumentParser(description=__doc__)
for name in ("stock", "vive", "fixtures", "output", "admission"):
    p.add_argument("--" + name, type=Path, required=True)
p.add_argument("--cpus", required=True)
p.add_argument("--revision", required=True)
args = p.parse_args()
bins = {"stock": args.stock, "vive": args.vive}
cases = ("short", "medium", "large")
seed = 20261031
rng = random.Random(seed)
orders = {}
for case in cases:
    orders[case] = [("stock", "vive"), ("vive", "stock")] * 12
    rng.shuffle(orders[case])
env = {k: v for k, v in os.environ.items() if not k.startswith(("VIVE_", "ASAN_", "UBSAN_"))}

def utc():
    return datetime.now(timezone.utc).isoformat()

def command(name, case):
    return ["taskset", "-c", args.cpus, str(bins[name]), "-v", "error", "-y",
            "-threads:v", "1", "-f", "matroska", "-i", str(args.fixtures / (case + "-input.mkv")),
            "-map", "0:v:0", "-map", "0:a:0", "-c:v", "mpeg4", "-bf", "2",
            "-g", "12", "-q:v", "3", "-threads:v", "1", "-c:a", "copy", "-f", "matroska", "-"]

args.output.mkdir(parents=True, exist_ok=False)
(args.output / "commands.json").write_text(json.dumps({case: {arm: command(arm, case) for arm in bins} for case in cases}, indent=2) + "\n")
(args.output / "admission.json").write_text(args.admission.read_text())
(args.output / "metadata.json").write_text(json.dumps({"candidate_revision": args.revision,
    "cpus": args.cpus, "seed": seed, "blocks_per_case": 24, "warmups_per_arm_case": 1,
    "cwd": str(Path.cwd()), "started_utc": utc(), "clock": "perf_counter_ns around taskset child",
    "cpu_accounting": "RUSAGE_CHILDREN user and system deltas", "sink": "nonseekable stdout to /dev/null",
    "environment_removed_prefixes": ["VIVE_", "ASAN_", "UBSAN_"]}, indent=2) + "\n")
receipts = (args.output / "runs.jsonl").open("w", buffering=1)

def run(name, case, phase):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    began = utc()
    start = time.perf_counter_ns()
    result = subprocess.run(command(name, case), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                            stderr=subprocess.PIPE, env=env)
    wall = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    values = (wall, round((after.ru_utime-before.ru_utime)*1e9), round((after.ru_stime-before.ru_stime)*1e9))
    receipts.write(json.dumps({"phase": phase, "case": case, "arm": name, "started_utc": began,
        "finished_utc": utc(), "returncode": result.returncode, "wall_ns": values[0],
        "user_ns": values[1], "system_ns": values[2], "stderr": result.stderr.decode(errors="replace")}) + "\n")
    if result.returncode:
        raise RuntimeError((name, case, result.returncode, result.stderr.decode(errors="replace")))
    return values

for case in cases:
    for arm in bins:
        run(arm, case, "warmup")
started = utc()
with (args.output / "rows.tsv").open("w", newline="", buffering=1) as file:
    writer = csv.writer(file, delimiter="\t")
    writer.writerow(("block", "case", "position", "arm", "wall_ns", "user_ns", "system_ns"))
    for block in range(24):
        order = list(cases)
        rng.shuffle(order)
        for case in order:
            for position, arm in enumerate(orders[case][block], 1):
                writer.writerow((block + 1, case, position, arm, *run(arm, case, "measured")))
(args.output / "interval.json").write_text(json.dumps({"started_utc": started, "finished_utc": utc()}, indent=2) + "\n")
receipts.close()
