"""Measure complete raw PCM ffprobe commands, with equal packet output."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
from time import perf_counter_ns


def measure(build, rounds):
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        media = Path(tmp) / "stereo.s16le"
        for size in (65536, 16777216):
            media.write_bytes(bytes(range(256)) * (size // 256))
            argv = ["-v", "error", "-f", "s16le", "-sample_rate", "44100", "-ch_layout", "stereo",
                    "-show_packets", "-show_entries", "packet=pos,size,pts,dts,duration", "-of", "csv=p=0", str(media)]
            def sample(arm):
                start = perf_counter_ns()
                out = subprocess.run([build / arm / "ffprobe", *argv], capture_output=True, check=True)
                return perf_counter_ns() - start, out.stdout, out.stderr
            _, expected, error = sample("stock")
            assert expected and not error
            trials = []
            for i in range(3 + rounds):
                pair = {}
                for arm in (("stock", "vive") if i % 2 else ("vive", "stock")):
                    elapsed, out, err = sample(arm)
                    assert out == expected and not err
                    pair[arm] = elapsed
                if i >= 3:
                    trials.append(pair)
            med = {arm: statistics.median(row[arm] for row in trials) / 1e6 for arm in ("stock", "vive")}
            ratios = [row["vive"] / row["stock"] for row in trials]
            lower, _, upper = statistics.quantiles(ratios, method="inclusive")
            rows.append({"input_bytes": size, "packets": len(expected.splitlines()), "median_ms": med,
                         "paired_vive_over_stock": statistics.median(ratios), "ratio_iqr": [lower, upper],
                         "trials_ns": trials})
    return {"cpu_affinity": sorted(os.sched_getaffinity(0)), "warmup_pairs": 3, "media": rows}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--report", type=Path, required=True)
    p.add_argument("--rounds", type=int, default=24)
    a = p.parse_args()
    a.report.write_text(json.dumps(measure(a.build.resolve(), a.rounds), indent=2) + "\n")
