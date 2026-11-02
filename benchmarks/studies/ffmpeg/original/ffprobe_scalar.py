"""Time equal PCM packet listings from upstream FFprobe and two standalone builds."""
import argparse
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
from time import perf_counter_ns


def trial(exe, options, expected):
    start = perf_counter_ns()
    with subprocess.Popen([exe, *options], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        cpus = sorted(os.sched_getaffinity(p.pid))
        out, err = p.communicate()
        end = perf_counter_ns()
    assert p.returncode == 0 and not err and out == expected
    return {"pid": p.pid, "cpus": cpus, "start_ns": start, "end_ns": end, "elapsed_ns": end-start}


def measure(programs, work, rounds):
    work.mkdir(parents=True, exist_ok=True)
    file = work / "stereo.s16le"
    cases = []
    orders = tuple(itertools.permutations(programs))
    for size in (65536, 16777216):
        file.write_bytes(bytes(range(256)) * (size // 256))
        options = ["-v", "error", "-f", "s16le", "-sample_rate", "44100", "-ch_layout", "stereo",
                   "-show_packets", "-show_entries", "packet=pos,size,pts,dts,duration", "-of", "csv=p=0", file]
        oracle = subprocess.run([programs["stock"], *options], capture_output=True, check=True)
        assert oracle.stdout and not oracle.stderr
        triples = []
        for i in range(3+rounds):
            row = {key: trial(programs[key], options, oracle.stdout) for key in orders[i % len(orders)]}
            if i >= 3:
                triples.append(row)
        ratios = [r["after"]["elapsed_ns"] / r["before"]["elapsed_ns"] for r in triples]
        quartiles = statistics.quantiles(ratios, method="inclusive")
        cases.append({"pcm_bytes": size, "packets": len(oracle.stdout.splitlines()),
                      "argv": list(map(str, options)), "rounds": rounds,
                      "median_ms": {k: statistics.median(r[k]["elapsed_ns"] for r in triples)/1e6 for k in programs},
                      "paired_after_before": statistics.median(ratios), "ratio_iqr": [quartiles[0], quartiles[2]],
                      "trials": triples})
    return {"cpu_affinity": sorted(os.sched_getaffinity(0)), "warmup_triples": 3, "cases": cases}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "before", "after", "work", "report"):
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--rounds", type=int, default=24)
    a = p.parse_args()
    programs = {k: getattr(a, k).resolve() for k in ("stock", "before", "after")}
    a.report.write_text(json.dumps(measure(programs, a.work, a.rounds), indent=2) + "\n")
