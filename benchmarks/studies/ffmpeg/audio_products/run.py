#!/usr/bin/env python3
"""Time the registered D-Cinema, SMPTE 302M and DVD/Blu-ray PCM processes."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import tempfile
import time

from workloads import commands

PROFILES = {
    "disc": ("disc-owned", ("stock", "owned", "reordered", "checked"), "--enable-libvive-disc-owner"),
    "s302m": ("s302m-owned", ("stock", "owned", "checked"), "--enable-libvive-s302m-owner"),
    "daud": ("daud-selected", ("stock", "previous", "checked"), "--enable-libvive-pcm-codec"),
}


def execute(exe, options, output, destination):
    with output.open("wb") as stream, tempfile.TemporaryFile() as errors:
        start = time.monotonic_ns()
        child = subprocess.Popen([exe, *options, destination], stdout=stream, stderr=errors)
        _, status, usage = os.wait4(child.pid, 0)
        elapsed = time.monotonic_ns() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        errors.seek(0)
        diagnostics = re.sub(rb" @ 0x[0-9a-fA-F]+\]", b"]", errors.read()).decode().splitlines()
    if child.returncode:
        raise RuntimeError(f"{exe} returned {child.returncode}: {diagnostics}")
    user_ns = round(usage.ru_utime * 1e9)
    system_ns = round(usage.ru_stime * 1e9)
    return {"wall_ns": elapsed, "user_ns": user_ns, "system_ns": system_ns,
            "child_cpu_ns": user_ns + system_ns}, diagnostics


def equal_files(left, right):
    if left.stat().st_size != right.stat().st_size:
        return False
    with left.open("rb") as a, right.open("rb") as b:
        return all(chunk == b.read(len(chunk)) for chunk in iter(lambda: a.read(1024 * 1024), b""))


def inspect(exe, role, flag):
    config = subprocess.run([exe, "-buildconf"], capture_output=True, check=True)
    flags = (config.stdout + config.stderr).decode().split()
    if (flag in flags) != (role != "stock"):
        raise ValueError(f"{role} does not have the expected registered configuration at {exe}")
    return {"executable": str(exe), "bytes": exe.stat().st_size, "checked_registration": flag in flags}


def case(job, actors, work, rounds, warmup_count):
    expected_diagnostics = None
    stock_output = work / "stock.out"
    for arm, exe in actors.items():
        observed = work / (arm + ".out")
        _, diagnostics = execute(exe, job.options, observed, "pipe:1")
        if arm == "stock":
            expected_diagnostics = diagnostics
            for line in diagnostics:
                if not re.fullmatch(r"\[s(?:16|32)le\] Application provided invalid, non monotonically increasing "
                                    r"dts to muxer in stream 0: (\d+) >= \1", line):
                    raise ValueError(f"unexpected codec diagnostic for {job.name}: {line}")
            if not observed.stat().st_size or (job.reference and not equal_files(job.reference, observed)):
                raise ValueError(f"stock output disagrees with the original sample model for {job.name}")
        elif diagnostics != expected_diagnostics or not equal_files(stock_output, observed):
            raise ValueError(f"{arm} output or diagnostics differs from stock for {job.name}")
    warmups, samples = [], []
    labels = list(actors)
    for i in range(rounds + warmup_count if rounds else 0):
        offset = i % len(labels)
        for arm in labels[offset:] + labels[:offset]:
            counters, diagnostics = execute(actors[arm], job.options, work / "unused.stdout", "/dev/null")
            if diagnostics != expected_diagnostics:
                raise ValueError(f"{arm} timed diagnostics differ for {job.name}")
            target = warmups if i < warmup_count else samples
            target.append({"round": i if i < warmup_count else i-warmup_count, "arm": arm, **counters})
    return {"name": job.name, "nominal_stereo_s16_bytes": job.nominal_bytes, "input_bytes": job.input_file.stat().st_size,
            "output_bytes": stock_output.stat().st_size, "channels": job.channels, "bits": job.bits, "frames": job.frames,
            "options": [str(arg) for arg in job.options], "diagnostics": expected_diagnostics, "warmups": warmups, "samples": samples,
            "median_ns": {arm: {m: median(s[m] for s in samples if s["arm"] == arm)
                                for m in ("wall_ns", "child_cpu_ns")} for arm in actors} if samples else {}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=PROFILES)
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_AUDIO_PRODUCTS"),
                        help="prepared source and registered products directory (or VIVE_AUDIO_PRODUCTS)")
    parser.add_argument("--arm", action="append", default=[], metavar="ARM=FFMPEG")
    parser.add_argument("--sources", type=Path, help="override the original port source directory")
    parser.add_argument("--original", action="store_true", help="include both original sizes and every historical channel/depth")
    parser.add_argument("--all-layouts", action="store_true", help="run every archived geometry at the bounded size")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if not args.cache: parser.error("supply --cache or VIVE_AUDIO_PRODUCTS")
    if args.samples < 1 or args.warmups < 0: parser.error("invalid sample or warmup count")
    cache = args.cache.resolve()
    profile, roles, flag = PROFILES[args.study]
    paths = {role: cache / "products" / args.study / ("vive" if role == "checked" else role) / "ffmpeg" for role in roles}
    paths.update((role, Path(path).resolve()) for role, path in (override.split("=", 1) for override in args.arm))
    source = args.sources.resolve() if args.sources else cache / "sources" / profile
    if args.cpu is not None: os.sched_setaffinity(0, {args.cpu})
    products = {role: inspect(exe, role, flag) for role, exe in paths.items()}
    sizes = [65536, 16777216] if args.original else [65536]
    with tempfile.TemporaryDirectory(prefix="vive-registered-pcm-") as temp:
        work = Path(temp)
        rows = [case(job, paths, work, 0 if args.check_only else args.samples, args.warmups)
                for job in commands(args.study, source, paths["stock"], work, sizes, args.original or args.all_layouts)]
    report = {"study": args.study, "host": platform.platform(), "affinity": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
              "original_geometry": args.original, "products": products, "rows": rows}
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
