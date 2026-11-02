"""Compare warmed complete H.264 decoding with identical packets on one CPU."""
import argparse
import datetime
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from h264_idct_bench import client

sys.path.insert(0, str(HERE.parents[1]))
from benchmarks.studies.ffmpeg.h264_intra.clock import measure, summarize


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--previous", type=Path, help="previous checked predictor implementation")
    p.add_argument("--cases", nargs="+", default=("baseline", "high", "high10", "intra16-8", "intra16-10"))
    p.add_argument("--streams", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--json", type=Path, required=True)
    p.add_argument("--cc", default="cc")
    p.add_argument("--pairs", type=int, default=12)
    p.add_argument("--repeats", type=int, default=12)
    p.add_argument("--cpu", type=int)
    args = p.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    builds = dict(stock=args.stock, vive=args.vive)
    if args.previous:
        builds["previous"] = args.previous
    arms = {name: work / name for name in builds}
    for name, build in builds.items():
        client(build.resolve(), arms[name], args.cc)
    streams = {name: args.streams / (name + ".h264") for name in args.cases}
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    try:
        rows = measure(arms, streams, args.pairs, args.repeats)
    except ValueError as exc:
        p.error(str(exc))
    summary = summarize(rows, streams, arms)
    output = dict(started_utc=start, finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  system=platform.platform(), cc=subprocess.check_output([args.cc,"--version"], text=True).splitlines()[0],
                  cpu=args.cpu, repeats=args.repeats, pairs=args.pairs, summary=summary, rows=rows)
    args.json.write_text(json.dumps(output, indent=2)+"\n")
    print(json.dumps(summary, indent=2))

if __name__ == "__main__":
    main()
