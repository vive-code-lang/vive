#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the original FFprobe file-backed option-write process study."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import wave

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def main():
    common = Path(subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--path-format=absolute",
                                          "--git-common-dir"], text=True).strip()).parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=os.getenv("VIVE_FFMPEG_FORMAT_PRODUCTS", common / ".research-cache/ffmpeg"))
    p.add_argument("--sources", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--rounds", type=int, default=6)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.rounds < 0 or args.rounds == 1:
        p.error("use zero for qualification or at least two paired timing blocks")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    cache = args.cache.resolve()
    sources = (args.sources or cache / "format-sources").resolve()
    product = cache / "historical/ffprobe-options"
    receipt = json.loads((product / "build.json").read_text())
    stock, checked = Path(receipt["stock_build"]) / "ffprobe", product / "ffprobe"
    runner = sources / "ffprobe-options/ports/ffmpeg/fftools/write_bench.py"
    spec = importlib.util.spec_from_file_location("historical_ffprobe_write", runner)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    with tempfile.TemporaryDirectory(prefix="vive-ffprobe-options-") as temporary:
        work = Path(temporary)
        (work / "format.txt").write_text("json")
        with wave.open(str(work / "input.wav"), "wb") as stream:
            stream.setparams((2, 2, 48000, 4096, "NONE", "not compressed"))
            stream.writeframes(bytes(range(256)) * 64)
        qualified = []
        for count in (1, 64):
            flags = ["-v", "error", *(["-/of", "format.txt"] * count), "-show_entries", "format=size", "input.wav"]
            rows = [subprocess.check_output([program, *flags], cwd=work) for program in (stock, checked)]
            if rows[0] != rows[1] or int(json.loads(rows[0])["format"]["size"]) != (work / "input.wav").stat().st_size:
                raise ValueError(f"FFprobe size JSON differs at {count} option-file reads")
            qualified.append({"option_file_reads": count, "wav_bytes": 16428, "stdout_bytes": len(rows[0])})
    samples = module.measure(stock, checked, args.rounds) if args.rounds else {}
    receipt["stock_build"] = "$STOCK_BUILD"
    report = {"study": "ffmpeg-command-ffprobe-options", "products": receipt, "qualified": qualified,
              "rounds": args.rounds, "cpu_affinity": sorted(os.sched_getaffinity(0)), "samples": samples}
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
