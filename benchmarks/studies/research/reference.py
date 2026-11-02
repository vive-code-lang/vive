"""Run native Lean probes against the selected checkout's compiled Core modules."""

import importlib.util
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

from .common import HERE, ROOT

sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.studies.core.optimizer.probe import text_bytes


def older_core(core):
    return not (core / ".lake/build/lib/lean/Vive/Compiler/Load.olean").is_file()


def scalar_source(out, core):
    source = ROOT / "core/bench/scalar-inputs/inputs.vive"
    if older_core(core):
        # Both measured revisions have identical procedures. The older loader
        # requires the storage directive at the beginning of the translation unit.
        wrapped = out / "inputs.vive"
        wrapped.write_text("import storage\n" + source.read_text())
        return wrapped
    return source


def core_info(core):
    return dict(revision=subprocess.check_output(["git", "-C", core, "rev-parse", "HEAD"], text=True).strip(),
                compiler_text_bytes=text_bytes(core / ".lake/build/bin/nativeC"))


def executable(out, args, source):
    core = (args.core or ROOT / "core").resolve()
    if not (core / ".lake/build/bin/nativeC.trace").is_file():
        raise ValueError(f"Build nativeC in {core} first (lake build nativeC)")
    lake = Path(lake_for(core, args.lake)).resolve()
    lean = lake.with_name("lean")
    harness = ROOT / "core/bench/resource/fault-stack/timing/run.py"
    spec = importlib.util.spec_from_file_location("fault_stack_probe", harness)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if older_core(core):
        # Adapt only the public loader and namespace. The timed Lean body,
        # argument histories, reference operations and correctness checks are shared.
        text = source.read_text().replace("import Vive.Compiler.Load\n", "").replace("Vive.Core", "Vive.Values")
        text = text.replace("Vive.Compiler.load source", "IO.ofExcept (check (← readProgram source))")
        source = out / source.name
        source.write_text(text)
    return module.build(core, source.stem, out, str(lean), os.environ.get("CC", "clang"), source=source)


def calls(out, args):
    probe = executable(out, args, HERE / "Reference.lean")
    source = scalar_source(out, args.core)
    count = args.rows
    times = {"fresh": [], "prepared": []}
    for i in range(args.samples):
        order = list(times) if i % 2 == 0 else list(reversed(times))
        for mode in order:
            data = subprocess.check_output([probe, source, mode, str(count)], text=True)
            elapsed, checksum, accepted = map(int, data.split())
            times[mode].append(elapsed / count)
    return dict(core=core_info(args.core), calls=count, successful=accepted, refused=count - accepted, checksum=checksum,
                ns_per_call=times, medians_ns_per_call={k: statistics.median(v) for k, v in times.items()})


def disposer(out, args):
    source = ROOT / "core/bench/resource/fault-stack/timing/ReleaseBench.lean"
    probe = executable(out, args, source)
    rows = []
    for shape, length in (("record", 8), ("buffer", 256), ("compact", 256), ("indexed", 256)):
        durations = []
        for _ in range(args.samples):
            output = subprocess.check_output([probe, shape, str(length), "64"], text=True)
            elapsed, checksum = map(int, output.split())
            durations.append(elapsed / 64)
        rows.append(dict(shape=shape, resources=length, checksum=checksum, ns_per_release=durations,
                         median_ns_per_release=statistics.median(durations)))
    return dict(core=core_info(args.core), releases_per_sample=64, runs=rows)


def scalar_inputs(out, args):
    # Keep each export separate so a larger caller cannot hide the cost of
    # checking an immediate, a repeated by-value float, or a loop-bound literal.
    probe = ROOT / "benchmarks/studies/core/optimizer/probe.py"
    source = scalar_source(out, args.core)
    result = {}
    for name in ("integer", "float_bits", "counted_prefix"):
        command = [sys.executable, str(probe), "--core", str(args.core),
                   "--repeats", str(args.samples), "--out", str(out / name)]
        if args.check_only:
            command.append("--check")
        command += ["source", str(source), name]
        result[name] = json.loads(subprocess.check_output(command, text=True))
    return dict(source="core/bench/scalar-inputs/inputs.vive", exports=result)
