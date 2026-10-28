# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Link an existing checked native export with three deliberately wrong grants."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def compare(core, products, cc):
    units = [products / (name + ".c") for name in
             ["pair", "absence", "rejected_spawn", "reuse", "joined_unobserved"]]
    executable = products / "counterprovider"
    subprocess.run([cc, "-O3", "-flto", "-std=c11", "-pthread", "-I", core / "runtime",
                    "-include", HERE / "provider.h", *units, HERE / "counterprovider.c",
                    "-o", executable], check=True)
    # Status, output, workers, joins, created, transferred, closed, fd0 valid,
    # fd0 content, and a still-live unjoined worker in /proc.
    expected = {
        "honest": [1, 4602, 2, 2, 2, 2, 2, 0, 0, 0],
        "early":  [0, 151, 2, 1, 1, 1, 1, 0, 0, 1],
        "joined": [0, 151, 1, 1, 1, 0, 0, 1, 123, 0],
        "zero":   [0, 151, 2, 2, 2, 1, 1, 1, 123, 0],
    }
    results = {}
    for label, wanted in expected.items():
        child = subprocess.Popen([executable, label], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        stdout, stderr = child.communicate(timeout=45)
        assert child.returncode == 0, (label, stderr)
        line, events = stdout.splitlines()
        observed = list(map(int, line.split()))
        assert observed == wanted, (label, observed, wanted)
        results[label] = {"pid": child.pid, "observed": observed, "events": events.strip()}
    (products / "counterproviders.json").write_text(json.dumps(results, indent=2) + "\n")
    print("One honest and three dishonest providers distinguished by file/worker state")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("products", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--cc", default="cc")
    opts = parser.parse_args()
    compare(opts.core.resolve(), opts.products.resolve(), opts.cc)
