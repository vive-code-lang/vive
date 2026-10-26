"""Check five complete reflected streams, then time six registered CLI implementations."""
import argparse
import csv
from datetime import datetime, timezone
import json
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time

PORT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(PORT / "authoring/transcode"))
from hflip_bench import CASES, command, reflect

ARMS = ("stock", "c", "published", "bound", "packed4", "generic")
SEED = 20261027


def verify(programs, fixtures):
    facts = {}
    for name, (layout, width, height, frames, ext) in CASES.items():
        movie = fixtures / f"{name}.{ext}"
        unfiltered = subprocess.check_output(command(programs["stock"], "stock", movie, layout, "pipe:1", False),
                                             stderr=subprocess.PIPE)
        if layout == "rgb24":
            assert unfiltered == (fixtures / f"{name}.raw").read_bytes()
        expected = reflect(unfiltered, layout, width, height)
        for arm, exe in programs.items():
            actual = subprocess.check_output(command(exe, arm, movie, layout, "pipe:1"), stderr=subprocess.PIPE)
            assert actual == expected, (name, arm)
        facts[name] = dict(width=width, height=height, frames=frames, pixel_format=layout, bytes=len(expected))
    return facts


def orders(rng):
    """Four repetitions of a six-arm balanced order."""
    schedule = []
    for _ in range(4):
        arms = list(ARMS)
        rng.shuffle(arms)
        block = [[arms[(i + shift) % len(arms)] for i in (0, 1, 5, 2, 4, 3)] for shift in range(len(arms))]
        rng.shuffle(block)
        schedule.extend(block)
    return schedule


def measure(programs, fixtures, out):
    rng = random.Random(SEED)
    calls = {(case, arm): command(exe, arm, fixtures / f"{case}.{ext}", layout, "/dev/null")
             for case, (layout, _, _, _, ext) in CASES.items() for arm, exe in programs.items()}
    for args in calls.values():
        subprocess.run(args, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
    schedules = {case: orders(rng) for case in CASES}
    rows = []
    began = datetime.now(timezone.utc).isoformat()
    start = time.monotonic()
    for block in range(24):
        cases = list(CASES)
        rng.shuffle(cases)
        for case_position, case in enumerate(cases, 1):
            for position, arm in enumerate(schedules[case][block], 1):
                t0 = time.perf_counter_ns()
                run = subprocess.run(calls[case, arm], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                     stderr=subprocess.PIPE)
                elapsed = time.perf_counter_ns() - t0
                if run.returncode:
                    raise RuntimeError(run.stderr.decode())
                rows.append(dict(block=block + 1, workload=case, case_position=case_position,
                                 position=position, arm=arm, wall_ns=elapsed))
    elapsed = time.monotonic() - start
    ended = datetime.now(timezone.utc).isoformat()
    with (out / "commands.tsv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)
    summary = {}
    for case in CASES:
        cohort = [r for r in rows if r["workload"] == case]
        blocks = [{r["arm"]: r["wall_ns"] for r in cohort if r["block"] == i} for i in range(1, 25)]
        summary[case] = {}
        for arm in ARMS:
            ratios = [b[arm] / b["c"] for b in blocks]
            q1, _, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
            summary[case][arm] = [q1, statistics.median(ratios), q3]
    result = dict(started_utc=began, ended_utc=ended, wall_seconds=elapsed, seed=SEED, observations=len(rows),
                  paired_q1_median_q3_relative_to_c=summary)
    (out / "commands.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ARMS:
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--fixtures", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--measure", action="store_true")
    a = p.parse_args()
    programs = {name: getattr(a, name).resolve() for name in ARMS}
    a.out.mkdir(parents=True, exist_ok=True)
    result = verify(programs, a.fixtures.resolve())
    (a.out / "command-qualification.json").write_text(json.dumps(result, indent=2) + "\n")
    if a.measure:
        measure(programs, a.fixtures.resolve(), a.out)
