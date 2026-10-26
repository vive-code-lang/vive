"""Time matched file-to-file audio transcodes in fresh Vive and FFmpeg processes."""

import argparse
import csv
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import (REFERENCE, REVISION, VIVE, bench_input, command, compare_bytes, execute,
                      reference_wav, verify_reference)
from reference import ROOT

CASES = (
    ("encode-mulaw", "s16le", "s16le", "mulaw"),
    ("encode-alaw", "s16le", "s16le", "alaw"),
    ("decode-mulaw", "mulaw", "mulaw", "s16le"),
    ("decode-alaw", "alaw", "alaw", "s16le"),
    ("wav-encode-mulaw", "wav", "s16le", "mulaw"),
    ("wav-decode-alaw", "wav", "alaw", "s16le"),
)
SEED = 20261026


def binary_details(binary):
    path = Path(binary).resolve()
    info = {"file_bytes":path.stat().st_size}
    if sys.platform == "darwin" and shutil.which("otool"):
        lines = execute(["otool", "-L", str(path)]).decode().splitlines()[1:]
        info["linked_libraries"] = [line.strip() for line in lines]
    elif sys.platform.startswith("linux") and shutil.which("ldd"):
        p = subprocess.run(["ldd", str(path)], capture_output=True, text=True)
        if p.returncode == 0:
            info["linked_libraries"] = [re.sub(r"\s*\(0x[\da-fA-F]+\)", "", line.strip())
                                        for line in p.stdout.splitlines() if line.strip()]
    return info


def once(args):
    # wait4 returns this particular child's resource record; peak RSS from a
    # process-wide cumulative RUSAGE_CHILDREN cannot be subtracted per run.
    with tempfile.TemporaryFile() as errors:
        start = time.perf_counter_ns()
        p = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=errors)
        _, status, usage = os.wait4(p.pid, 0)
        elapsed = time.perf_counter_ns() - start
        p.returncode = os.waitstatus_to_exitcode(status)
        if p.returncode:
            errors.seek(0)
            raise RuntimeError(f"{args} returned {p.returncode}: {errors.read().decode(errors='replace')}")
    return (elapsed, round(usage.ru_utime*1e9), round(usage.ru_stime*1e9),
            usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))


def benchmark(args, folder):
    if args.blocks < 2 or args.blocks % 2:
        raise ValueError("--blocks must be a positive even number to balance both launch orders")
    if not args.frames or any(n <= 0 for n in args.frames) or len(set(args.frames)) != len(args.frames):
        raise ValueError("--frames must list distinct positive frame counts")
    if args.cpu is not None:
        if not hasattr(os, "sched_setaffinity"):
            raise ValueError("--cpu requires Linux CPU affinity")
        os.sched_setaffinity(0, {args.cpu})  # inherited by both executables
    version = verify_reference(args.reference)
    candidate = "substituted" if args.substituted else "vive"
    candidate_exe = args.substituted or args.vive
    candidate_flags = "ffmpeg" if args.substituted else "vive"

    def portable(value):
        return str(value).replace(str(ROOT), "$VIVE_ROOT").replace(str(Path.home()), "$HOME")

    metadata = {
        "reference_revision":REVISION, "ffmpeg_version":[portable(v) for v in version],
        "comparison":"same FFmpeg host with replaced G.711 codecs" if args.substituted else "standalone Vive CLI versus FFmpeg",
        "candidate":candidate, "candidate_binary":portable(candidate_exe.resolve()),
        "ffmpeg_binary":portable(args.reference.resolve()), "platform":platform.platform(),
        "machine":platform.machine(), "logical_cpu":args.cpu, "seed":SEED,
        "blocks":args.blocks, "frames":args.frames, "channels":1, "rate_hz":8000,
        "clock":"perf_counter_ns", "boundary":"Popen to wait4: startup, file read, codec, file write, exit",
        "cpu_threads":"each FFmpeg codec/filter thread count is 1; the standalone Vive CLI uses one thread",
        "cache":"warm file-cache; no privileged cache eviction", "commands":{},
    }
    if args.substituted:
        metadata["candidate_version"] = [portable(v) for v in verify_reference(args.substituted)]
    for role, path in (("candidate_details", candidate_exe), ("reference_details", args.reference)):
        info = binary_details(path)
        if "linked_libraries" in info:
            info["linked_libraries"] = [portable(line) for line in info["linked_libraries"]]
        metadata[role] = info
    if sys.platform == "darwin":
        metadata["cpu_model"] = execute(["sysctl", "-n", "machdep.cpu.brand_string"]).decode().strip()
    elif Path("/proc/cpuinfo").exists():
        metadata["cpu_model"] = next((l.partition(":")[2].strip() for l in Path("/proc/cpuinfo").read_text().splitlines()
                                      if l.startswith("model name")), platform.machine())
    rng = random.Random(SEED)
    jobs, orders = {}, {}
    for label, infmt, payloadfmt, outfmt in CASES:
        for n in args.frames:
            src = folder / f"{label}-{n}.{infmt}"
            payload = bench_input(payloadfmt, n)
            src.write_bytes(reference_wav(args.reference, folder, payloadfmt, payload) if infmt == "wav" else payload)
            cmd, outputs = {}, {}
            for impl, exe, style in (("ffmpeg", args.reference, "ffmpeg"), (candidate, candidate_exe, candidate_flags)):
                dest = folder / f"{label}-{n}-{impl}.{outfmt}"
                cmd[impl] = command(exe, style, infmt, src, outfmt, dest)
                execute(cmd[impl])  # outside timers, warms both programs and input files
                outputs[impl] = dest.read_bytes()
            compare_bytes(label, outputs[candidate], outputs["ffmpeg"])
            expected = n * (2 if outfmt == "s16le" else 1)
            if len(outputs["ffmpeg"]) != expected:
                raise ValueError(f"{label}: expected {n} complete audio frames")
            jobs[label,n] = (cmd, outputs["ffmpeg"], src.stat().st_size)
            metadata["commands"][label] = {
                impl:["INPUT" if a == str(src) else "OUTPUT" if a == commandline[-1] else portable(a)
                      for a in commandline] for impl, commandline in cmd.items()}
            order = []
            for _ in range(args.blocks//2):
                pair = [("ffmpeg",candidate), (candidate,"ffmpeg")]
                rng.shuffle(pair)
                order.extend(pair)
            orders[label,n] = order
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out/"environment.json").write_text(json.dumps(metadata, indent=2) + "\n")
    keys = list(jobs)
    times = {key:{candidate:[], "ffmpeg":[]} for key in keys}
    with (args.out/"timings.tsv").open("w", buffering=1) as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("block","order","case","frames","program","input_bytes","output_bytes",
                    "wall_ns","user_ns","system_ns","max_rss_bytes"))
        for block in range(args.blocks):
            rng.shuffle(keys)
            for key in keys:
                cmd, expected, nbytes = jobs[key]
                for pos, impl in enumerate(orders[key][block]):
                    dest = Path(cmd[impl][-1])
                    dest.unlink()
                    metrics = once(cmd[impl])
                    compare_bytes(f"{key}/{impl}/block{block}", dest.read_bytes(), expected)
                    w.writerow((block,pos,*key,impl,nbytes,len(expected),*metrics))
                    times[key][impl].append(metrics[0])
    with (args.out/"summary.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("case","frames",f"{candidate}_median_ms","ffmpeg_median_ms",f"paired_{candidate}_ffmpeg","p25","p75"))
        for key, series in times.items():
            pairs = [a/b for a,b in zip(series[candidate],series["ffmpeg"])]
            low, _, high = statistics.quantiles(pairs, method="inclusive")
            w.writerow((*key, round(statistics.median(series[candidate])/1e6, 3),
                        round(statistics.median(series["ffmpeg"])/1e6, 3),
                        round(statistics.median(pairs), 4), round(low, 4), round(high, 4)))
    print(f"{len(keys)*2*args.blocks} byte-checked full-process samples in {args.out}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--vive", type=Path, default=VIVE)
    p.add_argument("--reference", type=Path, default=REFERENCE)
    p.add_argument("--substituted", type=Path, help="use an FFmpeg binary with Vive codecs as the candidate")
    p.add_argument("--out", type=Path, required=True, help="directory for raw timings, summary and settings")
    p.add_argument("--blocks", type=int, default=12)
    p.add_argument("--frames", type=int, nargs="+", default=[8000, 4194304])
    p.add_argument("--cpu", type=int)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-bench-") as d:
        benchmark(args, Path(d))


if __name__ == "__main__":
    main()
