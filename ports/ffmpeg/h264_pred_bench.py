"""Compare warmed complete H.264 decoding with identical packets on one CPU."""
import argparse
import datetime
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from h264_idct_bench import client

def timed(exe, stream, repeats):
    ns, frames, sample = map(int, subprocess.check_output([exe, "decode", stream, str(repeats)], text=True).split())
    return ns, frames, sample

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
    names = args.cases
    rng = random.Random(264)
    permutations = list(itertools.permutations(arms))
    if args.pairs % len(permutations):
        p.error("--pairs must include a whole set of balanced arm orders")
    orders = {n: permutations * (args.pairs // len(permutations)) for n in names}
    for batch in orders.values():
        rng.shuffle(batch)
    rows = []
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    for i in range(args.pairs):
        cases = list(names)
        rng.shuffle(cases)
        for n in cases:
            stream = args.streams / (n + ".h264")
            order = orders[n][i]
            values = {a: timed(arms[a], stream, args.repeats) for a in order}
            assert all(v[1:] == values["stock"][1:] for v in values.values())
            rows.append(dict(pair=i, stream=n, order=order, frames=values["stock"][1],
                             sample=values["stock"][2], ns={a: v[0] for a,v in values.items()}))
    summary = {}
    for n in names:
        obs = [r for r in rows if r["stream"] == n]
        summary[n] = dict(fps={a: statistics.median(r["frames"]*1e9/r["ns"][a] for r in obs)
                               for a in arms})
        for name in builds:
            if name == "vive":
                continue
            ratios = [r["ns"]["vive"] / r["ns"][name] for r in obs]
            q1, _, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
            summary[n]["vive_over_" + name] = statistics.median(ratios)
            summary[n]["iqr" if name == "stock" else "iqr_" + name] = [q1, q3]
    output = dict(started_utc=start, finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  system=platform.platform(), cc=subprocess.check_output([args.cc,"--version"], text=True).splitlines()[0],
                  cpu=args.cpu, repeats=args.repeats, pairs=args.pairs, summary=summary, rows=rows)
    args.json.write_text(json.dumps(output, indent=2)+"\n")
    print(json.dumps(summary, indent=2))

if __name__ == "__main__":
    main()
