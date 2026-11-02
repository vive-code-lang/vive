"""Reconstruct retained AVUtil timings, paired groups and output observations."""
import argparse
from collections import defaultdict
import csv
import gzip
import json
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
CLOCKS = ("frame_pool_ns", "frame_ns", "thread_ns", "wall_ns")
SHAPE = ("cohort", "profile", "phase", "case", "operation", "size", "frames", "mode", "samples", "input_frames")
RECEIPTS = ("output_bytes", "output_us", "iterations", "result_sum")


def table(path, details):
    with gzip.open(path, "rt") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    if "calls" in rows[0]:
        for row in rows:
            calls, successful, nonzero, one = (int(row[k]) for k in ("calls", "successful", "last_output_nonzero", "last_output_one"))
            assert 0 <= one <= nonzero <= successful <= calls, (path, row)
        registrations = defaultdict(int)
        for row in rows:
            registrations[row["registration"]] += int(row["calls"])
        return {"file": path.name, "rows": len(rows), "observed_calls": dict(registrations)}

    measurements, blocks = defaultdict(list), defaultdict(dict)
    for row in rows:
        for key in ("returncode", "status"):
            if key in row:
                assert int(row[key]) == 0, (path, row)
        clocks = {key: int(row[key]) for key in CLOCKS if key in row}
        assert clocks and all(ns > 0 for ns in clocks.values()), (path, row)
        shape = tuple((k, row[k]) for k in SHAPE if k in row)
        arm = row["arm"]
        iterations = int(row.get("iterations") or 1)
        for clock, ns in clocks.items():
            measurements[shape, arm, clock].append(ns / iterations)
        block = row.get("group") or row.get("pair")
        if block is not None and block != "":
            # Modes selected by symbol masks can share an arm label in the source.
            # Keep every physical sample and compare only unambiguous pairs.
            blocks[shape, block].setdefault(arm, []).append(row)

    pairs = defaultdict(list)
    for (shape, _), group in blocks.items():
        base = next((name for name in ("stock", "native", "ordinary_stock") if len(group.get(name, ())) == 1), None)
        if not base:
            continue
        original = group[base][0]
        for arm, samples in group.items():
            if arm == base or len(samples) != 1:
                continue
            row = samples[0]
            if row.get("iterations") == original.get("iterations"):
                for key in RECEIPTS:
                    if key in row:
                        assert row[key] == original[key], (path, shape, arm, key)
            for clock in CLOCKS:
                if clock in row:
                    scale = int(original.get("iterations") or 1) / int(row.get("iterations") or 1)
                    pairs[shape, arm, base, clock].append(int(row[clock]) / int(original[clock]) * scale)
    result = {"file": path.name, "rows": len(rows), "timing_series": len(measurements),
              "matched_ratio_series": len(pairs), "paired_samples": sum(map(len, pairs.values()))}
    if details:
        result["medians"] = [{**dict(s), "arm": a, "clock": c, "ns_per_iteration": median(v), "samples": len(v)}
                             for (s, a, c), v in measurements.items()]
        result["paired_ratios"] = [{**dict(s), "arm": a, "control": b, "clock": c, "median": median(v), "pairs": len(v)}
                                   for (s, a, b, c), v in pairs.items()]
    return result


def channel(path):
    with gzip.open(path, "rt") as stream:
        archive = json.load(stream)
        public = archive["public"]
    result = {}
    for name, row in public.items():
        times = {arm: median(s["ns_per_call"] for s in group) for arm, group in row["samples"].items()}
        assert all(abs(value - row["ns_median"][arm]) < 1e-3 for arm, value in times.items())
        assert len({s["result"] for group in row["samples"].values() for s in group}) == 1
        result[name] = {"calls_per_arm_round": archive["public_calls_per_arm_round"], "medians_ns": times}
    complete = {}
    for count, row in archive["complete_symbolic_channelmap"].items():
        clocks = {arm: {clock: median(s[clock] for s in samples) for clock in ("cpu_s", "wall_s")}
                  for arm, samples in row["samples"].items()}
        assert clocks == row["median"], (count, clocks, row["median"])
        complete[count] = clocks
    return {"public_operations": result, "complete_channelmap": complete}


def boundary_counts(folder):
    with gzip.open(folder / "linux-timing.json.gz", "rt") as stream:
        trace = json.load(stream)["trace_boundaries"]
    for calls in trace.values():
        assert calls["unref"] == calls["AVBUFFER_UNREF_PRESENT"] + calls["AVBUFFER_UNREF_EMPTY"]
    return trace


def placement(folder):
    with gzip.open(folder / "residual-linux.json.gz", "rt") as stream:
        report = json.load(stream)
    return {key: report[key] for key in ("profiles", "identical_stock_relinks", "elf", "whole_and_call_counts",
                                         "placement_interval", "placement", "full_output_preflight_bytes")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("fifo", "audio_fifo", "buffer", "buffer_pool", "frame", "channel_layout", "samplefmt"))
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    folder = HERE / "evidence" / args.family
    if args.family == "channel_layout":
        result = channel(folder / "linux-names-timing.json.gz")
    else:
        result = {"recorded_tables": [table(path, args.details) for path in sorted(folder.rglob("*.tsv.gz"))]}
        if args.family == "buffer":
            result["observed_symbol_calls"] = boundary_counts(folder)
        if args.family == "samplefmt":
            result["recorded_binary_placement"] = placement(folder)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
