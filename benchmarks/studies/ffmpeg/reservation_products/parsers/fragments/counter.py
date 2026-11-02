#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Count guest instructions in FFmpeg's registered ff_combine_frame on the original fragmented MP3 input."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE", ROOT / ".research-cache/ffmpeg"))
    p.add_argument("--cpu", type=int)
    p.add_argument("--repeats", type=int, default=1)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.repeats < 1:
        p.error("repeats must be positive")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    product = args.cache.resolve() / "historical/reservation-products/parser-fragments"
    mp3 = product / "media/mp3"
    refs = json.loads((HERE / "oracles.json").read_text())
    data = {}
    with tempfile.TemporaryDirectory(prefix="vive-parser-instructions-") as tmp:
        for origin in ("official", "git"):
            data[origin] = {}
            for arm in ("stock", "prior", "selected"):
                actor = product / origin / arm
                subprocess.run([sys.executable, HERE / "qualify.py", actor, "mp3", "fragmented", mp3],
                               stdout=subprocess.DEVNULL, check=True)
                counts = []
                for repeat in range(args.repeats):
                    dump = Path(tmp) / f"{origin}-{arm}-{repeat}.cg"
                    stdout = subprocess.check_output(["valgrind", "--quiet", "--tool=callgrind", "--collect-atstart=no",
                        "--toggle-collect=ff_combine_frame", "--callgrind-out-file=" + str(dump),
                        actor / "clock", "mp3", mp3, "0", "131072", "1", "0", "-"], text=True)
                    record = dump.read_text()
                    counts.append(int(re.search(r"^totals: (\d+)$", record, re.M).group(1)))
                    if "events: Ir" not in record or "ff_combine_frame" not in record or counts[-1] <= 0 or "frames=" not in stdout:
                        raise ValueError("the registered helper was not observed")
                data[origin][arm] = counts
    report = {"study": "ffmpeg-parser-fragments-ir", "machine": platform.machine(), "cpu_affinity": sorted(os.sched_getaffinity(0)),
              "scope": "Callgrind Ir while ff_combine_frame is active, including its callees, on the original 131072-byte fragmented MP3 parse.",
              "original": refs["historical_callgrind_ir"], "observed": data}
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
