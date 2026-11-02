"""Private procedure resolution on balanced call trees and the FFmpeg transcode driver."""

import ctypes
import os
from pathlib import Path
import runpy
import subprocess

from .common import ROOT
from .reference import older_core
from benchmarks.cases.opt_diagnostics.probe import collect


def jobs(out, core, with_checker=True):
    generator = runpy.run_path(str(ROOT / "ports/ffmpeg/results/compiler/private-procs/bench.py"))["fixture_text"]
    paths = []
    for procedures in (32, 128):
        source = out / f"tree-{procedures}.vive"
        program = generator(procedures - 1)
        source.write_text(program if older_core(core) else program.removeprefix("import storage\n"))
        paths.append((f"tree-{procedures}", source, "tree", []))
    port = ROOT / "ports/ffmpeg/transcode"
    source = port / "driver.vive"
    if older_core(core):
        wrapped = out / "transcode.vive"
        wrapped.write_text("import storage\nimport " + os.path.relpath(source, out) + "\n")
        source = wrapped
    paths.append(("transcode", source, "transcode", ["--trust-foreign-module", str(port / "media.vive")]))
    commands = {}
    for name, source, entry, flags in paths:
        if with_checker:
            commands[name + "-check"] = [core / ".lake/build/bin/vive", "check", source]
        commands[name + "-export"] = [core / ".lake/build/bin/nativeC", "export", source, entry, "vive_" + entry, *flags]
    return commands


def check_tree(unit, procedures, core):
    lib = unit.with_suffix(".so")
    subprocess.run([os.environ.get("CC", "clang"), "-O2", "-shared", "-fPIC", "-std=c11",
                    "-I", core / "runtime", unit, "-o", lib], check=True)
    fn = ctypes.CDLL(str(lib)).vive_tree
    word = ctypes.c_uint64
    fn.argtypes, fn.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
    out = word()
    leaves = range((procedures - 1) // 2, procedures - 1)
    if not fn(7, ctypes.byref(out)) or out.value != 7 + sum(leaves):
        raise ValueError("the emitted private call tree reached the wrong leaves")


def run(out, args):
    core = args.core.resolve()
    runs = {}
    for name, command in jobs(out, core).items():
        target = out / (name + (".c" if name.endswith("-export") else ".stdout"))
        samples = [collect(command, core, target, not args.check_only) for _ in range(args.samples)]
        row = dict(samples=samples)
        if name.endswith("-export"):
            row["emitted_c_bytes"] = target.stat().st_size
            if name.startswith("tree-"):
                check_tree(target, int(name.split("-")[1]), core)
        runs[name] = row
    return dict(runs=runs)
