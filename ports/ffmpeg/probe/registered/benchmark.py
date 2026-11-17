"""Time real report selection and formatting in interleaved FFprobe processes."""
import argparse
import json
import platform
import random
import statistics
import subprocess
import time
from pathlib import Path


def benchmark(builds, work, iterations):
    work.mkdir(parents=True, exist_ok=True)
    media = work / "packet-clock.nut"
    subprocess.run([builds["stock"] / "ffmpeg", "-v", "error", "-y", "-f", "lavfi", "-i",
                    "testsrc2=size=8x8:rate=600", "-frames:v", "12000", "-c:v", "rawvideo", "-f", "nut", media],
                   check=True)
    packet = ["-show_entries", "packet=stream_index,pts,dts,duration,size,flags"]
    cases = {f"packet-{writer}": [*packet, "-of", writer, media] for writer in ("json","compact","xml")}
    cases.update({"decoded-frames-json": ["-show_entries","frame=media_type,pts,width,height,pict_type","-of","json",media],
                  "pixel-formats-json": ["-show_pixel_formats","-of","json"]})
    samples = {name: {label: [] for label in builds} for name in cases}
    for name, args in cases.items():
        expected = subprocess.check_output([builds["stock"] / "ffprobe", "-v", "error", *args])
        for label, root in builds.items():
            if label != "stock" and subprocess.check_output([root / "ffprobe", "-v", "error", *args]) != expected:
                raise RuntimeError(f"{label}/{name} produced different output from stock")
    order = random.Random(20261117)
    for _ in range(iterations):
        workloads = list(cases)
        order.shuffle(workloads)
        for name in workloads:
            candidates = list(builds)
            order.shuffle(candidates)
            for label in candidates:
                start = time.perf_counter_ns()
                subprocess.run([builds[label] / "ffprobe", "-v", "error", *cases[name]],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
                samples[name][label].append((time.perf_counter_ns() - start) / 1e6)
    return {"host": platform.platform(), "iterations": iterations,
            "median_ms": {k:{label:statistics.median(times) for label,times in group.items()} for k,group in samples.items()},
            "samples_ms": samples}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock",type=Path,required=True)
    parser.add_argument("--checked",type=Path,required=True)
    parser.add_argument("--baseline",type=Path,help="an additional Vive build to time")
    parser.add_argument("--work",type=Path,required=True)
    parser.add_argument("--iterations",type=int,default=13)
    parser.add_argument("--report",type=Path)
    args = parser.parse_args()
    builds = {"stock":args.stock}
    if args.baseline: builds["baseline"] = args.baseline
    builds["checked"] = args.checked
    report = json.dumps(benchmark(builds,args.work,args.iterations),indent=2)+"\n"
    if args.report: args.report.write_text(report)
    print(report,end="")
