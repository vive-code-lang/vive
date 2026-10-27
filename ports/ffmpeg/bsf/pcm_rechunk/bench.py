"""Measure whole FFmpeg processes copying genuine audio through the registered BSF."""
import argparse
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from daud.bench import ticks

def run(args, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout

def measure(cmd, count):
    start = time.perf_counter_ns()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    for _ in range(count):
        subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    elapsed = time.perf_counter_ns() - start
    cpu = after.ru_utime - before.ru_utime + after.ru_stime - before.ru_stime
    return {"wall_ns": elapsed, "cpu_ns": round(cpu * 1e9)}

def bench(build, source, work, cpu, rounds):
    os.sched_setaffinity(0, {cpu})
    topology = Path("/sys/devices/system/cpu")
    mask = int((topology / f"cpu{cpu}/topology/thread_siblings").read_text().replace(",", ""), 16)
    sibling, = (n for n in range(mask.bit_length()) if n != cpu and mask & (1 << n))
    work.mkdir(parents=True, exist_ok=True)
    arms = ("stock", "vive")
    tools = {a: build / a / "ffmpeg" for a in arms}
    original = source.read_bytes()
    frame = original[:4 + int.from_bytes(original[:2], "big")]
    pcm = run([tools["stock"], "-v", "error", "-f", "daud", "-i", "pipe:0",
               "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], frame)
    results = []
    for size, count in (("small", 2), ("large", 466)):
        film, raw = work / f"{size}.302", work / f"{size}.s16le"
        film.write_bytes(frame * count)
        raw_bytes = film.stat().st_size // 12 * 12
        raw.write_bytes((pcm * (1 + raw_bytes // len(pcm)))[:raw_bytes])
        for label, option in (("aligned", None), ("split", "n=64:p=0"), ("append", "n=4096:p=0"),
                              ("fractional", "r=30000/1001:p=0")):
            path = film if option is None else raw
            input_args = ["-f", "daud"] if option is None else ["-f","s16le","-ar","96000","-ch_layout","5.1(side)"]
            codec = [] if option is None else ["-bsf:a", "pcm_rechunk=" + option]
            args = ["-nostdin", "-v", "error", "-y", *input_args, "-i", path, "-map", "0:a:0",
                    "-c:a", "copy", *codec, "-f", "daud" if option is None else "s16le"]
            expected = path.read_bytes()
            for arm in arms:
                assert run([tools[arm], *args, "pipe:1"]) == expected, (arm, label)
            repeats = 4 if size == "small" else 1
            trials = []
            for index in range(rounds):
                order = arms if index % 2 == 0 else arms[::-1]
                before = ticks(sibling)
                trial = {"order": list(order)}
                for arm in order:
                    trial[arm] = measure([tools[arm], *args, os.devnull], repeats)
                after = ticks(sibling)
                trial["sibling_total_idle_ticks"] = [after[0] - before[0], after[1] - before[1]]
                trials.append(trial)
            ratios = [trial["vive"]["cpu_ns"] / trial["stock"]["cpu_ns"] for trial in trials]
            total, idle = map(sum, zip(*(t["sibling_total_idle_ticks"] for t in trials)))
            row = {"size": size, "path": label, "input_bytes": len(expected), "cpu": cpu, "sibling": sibling,
                   "runs_per_arm_per_pair": repeats, "sibling_total_idle_ticks": [total, idle],
                   "paired_cpu_ratio_median": statistics.median(ratios),
                   "paired_cpu_ratio_quartiles": statistics.quantiles(ratios, method="inclusive"),
                   "median_ms": {arm: statistics.median(t[arm]["cpu_ns"] for t in trials)
                                / (1e6 * repeats) for arm in arms}, "pairs": trials}
            results.append(row)
            print(size, label, row["median_ms"], row["paired_cpu_ratio_median"], (total, idle), flush=True)
    return results

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "official", "work", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cpu", required=True, type=int)
    p.add_argument("--rounds", type=int, default=32)
    args = p.parse_args()
    rows = bench(args.build.resolve(), args.official, args.work.resolve(), args.cpu, args.rounds)
    args.report.write_text(json.dumps(rows, indent=2) + "\n")
