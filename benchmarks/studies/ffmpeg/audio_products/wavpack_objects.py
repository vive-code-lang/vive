#!/usr/bin/env python3
"""Reissue and compile the historical registered WavPack encoder residual root."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import tempfile
import time

from run import equal_files


def measured(fn):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    result = fn()
    wall = time.monotonic_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return result, {"wall_ns": wall, "child_cpu_ns": round(1e9 * ((after.ru_utime - before.ru_utime) +
                                                             (after.ru_stime - before.ru_stime)))}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=os.environ.get("VIVE_AUDIO_PRODUCTS"))
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--original-objects", type=Path, help="optional original Linux Clang 18 object tree")
    p.add_argument("--samples", type=int, default=3)
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--cpu", type=int)
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    if not a.cache or a.samples < 1: p.error("a prepared cache and a positive sample count are required")
    if a.cpu is not None: os.sched_setaffinity(0, {a.cpu})
    base = a.cache.resolve() / "wavpack"
    rows = []
    with tempfile.TemporaryDirectory(prefix="vive-wavpack-issue-") as tmp:
        dest = Path(tmp)
        for app in ("8cd", "0e829"):
            root = base / "sources" / app
            spec = importlib.util.spec_from_file_location("wv_native_exports", root / "ports/ffmpeg/native_exports.py")
            exports = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(exports)
            source = root / "ports/ffmpeg/wavpack/encoder"
            for tag in ("2b90", "807e"):
                native = base / "issuers" / tag / "core/.lake/build/bin/nativeC"
                samples = []
                for _ in range(1 if a.check_only else a.samples):
                    generated, issue = measured(lambda: exports.export_sources(native, dest, [(source/"residual.vive", ("wv_encode_words",))]))
                    c, = generated
                    obj = c.with_suffix(".o")
                    command = [a.cc, "-std=c11", "-O2", "-fPIC", "-O3", "-I", root/"core/runtime", "-include",
                               source/"wv_encode_exports.h", "-c", c, "-o", obj]
                    _, clang = measured(lambda: subprocess.run(command, check=True))
                    if a.original_objects and not equal_files(obj, a.original_objects/app/tag/"encoder/wv_encode_words.o"):
                        raise ValueError(f"{app}/{tag} did not reproduce its original Clang object")
                    if not a.check_only: samples.append({"nativeC": issue, "clang": clang})
                rows.append({"port": app, "issuer": tag, "c_bytes": c.stat().st_size, "object_bytes": obj.stat().st_size,
                             "original_object_equal": True if a.original_objects else None, "samples": samples})
    report = {"host": platform.platform(), "cpu": a.cpu, "cc": a.cc, "rows": rows}
    text = json.dumps(report, indent=2) + "\n"
    if a.out:
        a.out.parent.mkdir(parents=True, exist_ok=True)
        a.out.write_text(text)
    else: print(text, end="")


if __name__ == "__main__":
    main()
