# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Recompute this study's comparisons from the restored observations."""
from collections import Counter
import gzip
import json
from math import ceil
from pathlib import Path
from statistics import median

HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE / f"{name}.json").read_bytes())


def server(host, study, record):
    blocks = {}
    with gzip.open(HERE / f"{host}-{study}.jsonl.gz", "rt") as stream:
        for line in stream:
            row = json.loads(line)
            latencies = sorted(t for c in row["clients"] for t in c["latency_ns"])
            assert len(latencies) == row["requests"]
            assert (median(latencies), latencies[ceil(.95 * len(latencies)) - 1]) == (row["p50_ns"], row["p95_ns"])
            key = row["workload"], row["workers"], row["arm"]
            blocks.setdefault(key, []).append(row)
    for row in record["medians"]:
        key = row["workload"], row["workers"], row["arm"]
        trials = blocks[key]
        assert len(trials) == record["config"]["blocks"]
        assert all(row[field] == median(t[field] for t in trials)
                   for field in ("p50_ns", "p95_ns", "ops_per_second"))
        print(study, *key, "p50 / p95 µs", row["p50_ns"] / 1000, row["p95_ns"] / 1000,
              "requests/s", round(row["ops_per_second"]))


def report(host, data):
    print(host, data["versions"]["cc"])
    assert not any(data["conformance"].values())
    for package in ("wire", "index", "journal", "service", "game"):
        rows = [v for k, v in data["claims"].items() if k.startswith(package + ".")]
        proved = Counter(k for row in rows for k, status in row.items() if status == "proved")
        print(package, len(rows), dict(proved))
    for arm, builds in data["builds"].items():
        assert not any(b["status"] for b in builds)
        for phase in ("fresh", "unchanged", "edit"):
            trials = [b for b in builds if b["phase"] == phase]
            print(arm, phase, "ms", round(median(b["wall_ns"] for b in trials) / 1e6, 2),
                  "MiB", round(median(b["peak_rss_bytes"] for b in trials) / 2**20, 2))
    earlier = read(host)
    for study, record in earlier["kv"].items():
        server(host, study, record)
    samples = {}
    for row in data["exports"]["observations"]:
        if row["trial"]:
            trials = samples.setdefault(row["case"], {})
            trials.setdefault(row["trial"], {})[row["arm"]] = row["ns"]
    for cell in data["exports"]["cells"]:
        pairs = samples[cell["case"]].values()
        ratio = median(p["after"] / p["before"] for p in pairs)
        assert ratio == cell["median_ratio"]
        print("C export", cell["case"], round(ratio, 3), cell["interval95"])
    for group in (("tasks-opt", "repeat-2", "repeat-3"), ("tasks-holdout", "holdout-2", "holdout-3")):
        series = [earlier["tasks"][k] for k in group] + [data["tasks"][group[0]]]
        for runs in zip(*(s["rows"] for s in series), strict=True):
            ratios = [median(b / a for a, b in zip(run["before"], run["after"], strict=True))
                      for run in runs]
            print("workers", runs[0]["workers"], "steps", runs[0]["rounds"],
                  "task time ratio", round(median(ratios), 3), "by run", [round(r, 3) for r in ratios])


if __name__ == "__main__":
    records = read("typing")
    inputs = records["initial"] | records["prepared"]
    for suffix in (".vive", ".toml"):
        print(suffix, Counter(row["status"] for path, row in inputs.items() if path.endswith(suffix)))
    final = read("final")
    for host in ("m5", "xeon"):
        report(host, final[host])
