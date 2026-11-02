#!/usr/bin/env python3
"""Run the standalone checked G.711/fixed-volume/WAVE command against FFmpeg."""
import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "ports/ffmpeg/wave"))
import volume_pipeline as original
from process_trace import observe


def process(program, argv, directory):
    start = time.perf_counter_ns()
    result = subprocess.run([program, *argv], cwd=directory, capture_output=True)
    elapsed = time.perf_counter_ns() - start
    result.check_returncode()
    if result.stdout or result.stderr:
        raise ValueError(f"{program} wrote a diagnostic: {result.stderr!r}")
    return elapsed


def exercise(size, programs, directory, warmups, samples):
    work = directory / str(size)
    work.mkdir()
    frames = (size - 58) // 2
    source, dest = work / "in.wav", work / "out.wav"
    source.write_bytes(original.wave(frames))
    argv = original.args(source.name, dest.name)
    expected = None
    for _, program in programs:
        dest.unlink(missing_ok=True)
        process(program, argv, work)
        output = dest.read_bytes()
        if expected is None:
            expected = output
        elif output != expected:
            raise ValueError(f"{size}-byte WAVE output differs from stock")
    info = original.inspect(expected)
    if source.stat().st_size != size or info["physical_bytes"] != size or info["fact_frames"] != frames:
        raise ValueError(f"unexpected checked WAVE geometry: {info}")
    warm, timed = [], []
    for index in range(-warmups, samples):
        order = programs if index % 2 == 0 else reversed(programs)
        for position, (name, program) in enumerate(order):
            dest.unlink()
            elapsed = process(program, argv, work)
            if dest.read_bytes() != expected:
                raise ValueError(f"{name} changed its WAVE output on trial {index}")
            (warm if index < 0 else timed).append({"run": index, "order": position,
                                                    "program": name, "wall_ns": elapsed})
    medians = {name: statistics.median(r["wall_ns"] for r in timed if r["program"] == name)
               for name, _ in programs} if timed else {}
    return {"input_bytes": size, "output": info, "argv": argv, "warmups": warm,
            "samples": timed, "median_wall_ns": medians}


def main():
    cache = Path(os.environ.get("VIVE_WAVE_PIPELINE", "/tmp/vive-wave-pipeline"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, default=cache / "stock/ffmpeg")
    parser.add_argument("--app", type=Path, default=cache / "product/vive-ffmpeg")
    parser.add_argument("--original", action="store_true", help="also run the original 16 MiB input")
    parser.add_argument("--check-transports", action="store_true", help="run the original 64 comparisons and held-open stdin")
    parser.add_argument("--trace-process", action="store_true", help="observe the original Linux file and pipe system calls with strace")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--warmups", type=int)
    parser.add_argument("--samples", type=int)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    programs = [("stock", args.stock.resolve()), ("vive", args.app.resolve())]
    if args.cpu is not None:
        if not hasattr(os, "sched_setaffinity"):
            parser.error("--cpu requires Linux CPU affinity")
        os.sched_setaffinity(0, {args.cpu})
    affinity = sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None
    stock_version = subprocess.check_output([programs[0][1], "-version"], text=True).splitlines()[:3]
    if not stock_version[0].startswith("ffmpeg version 8.1.1 "):
        parser.error("the historical stock control uses FFmpeg 8.1.1")
    warmups = (3 if args.original else 1) if args.warmups is None else args.warmups
    samples = (15 if args.original else 5) if args.samples is None else args.samples
    with tempfile.TemporaryDirectory(prefix="vive-wave-volume-") as temp:
        directory = Path(temp)
        report = {"study": "ffmpeg-wave-volume", "platform": platform.platform(),
                  "affinity": affinity, "original_geometry": args.original, "stock_version": stock_version,
                  "program_bytes": {name: path.stat().st_size for name, path in programs}, "cells": []}
        if args.check_transports:
            controls = SimpleNamespace(out=directory, stock=programs[0][1], app=programs[1][1])
            report["transports"] = original.checked(controls)
            reference, stock = original.held_pipe(controls.stock)
            output, checked = original.held_pipe(controls.app)
            if output != reference:
                raise ValueError("held-open stdin produced different WAVE bytes")
            report["held_pipe"] = {"stock": stock, "vive": checked}
        if args.trace_process:
            report["process_traces"] = observe(original, programs, directory)
        for size in original.SIZES if args.original else original.SIZES[:1]:
            report["cells"].append(exercise(size, programs, directory, 0 if args.check_only else warmups,
                                            0 if args.check_only else samples))
    result = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
