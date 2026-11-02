#!/usr/bin/env python3
"""Measure a small compiler workload with the historical source or its original generator."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.optimizer import downstream
from benchmarks.studies.core.optimizer.instructions import guest_instructions

OPT = ROOT / "core/bench/optimizer"


def collect(command, directory, target, measure, expected=0):
    with target.open("wb") as stream, tempfile.TemporaryFile() as error_stream:
        begin = time.perf_counter_ns() if measure else None
        child = subprocess.Popen(command, cwd=directory, stdout=stream, stderr=error_stream)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter_ns() - begin if measure else None
        if child.returncode != expected:
            error_stream.seek(0)
            raise SystemExit(f"{' '.join(map(str, command))} returned {child.returncode}, expected {expected}\n"
                             + error_stream.read().decode())
    if not measure:
        return {}
    return {"wall_ms": elapsed / 1e6, "cpu_ms": 1000 * (usage.ru_utime + usage.ru_stime),
            "user_ms": 1000 * usage.ru_utime, "system_ms": 1000 * usage.ru_stime,
            "peak_rss_bytes": usage.ru_maxrss * (1 if platform.system() == "Darwin" else 1024)}


def text_bytes(obj):
    darwin = platform.system() == "Darwin"
    output = subprocess.check_output(["size", "-m" if darwin else "-A", obj], text=True)
    pattern = r"Section (?:\(__TEXT, __text\)|__text):\s*(\d+)" if darwin else r"^\s*\.text(?:\.\S+)?\s+(\d+)"
    values = re.findall(pattern, output, re.MULTILINE)
    return sum(map(int, values))


def export(source, procedure):
    return ["export", source, procedure, "vive_bench_profile"] if procedure else [source]


def requests(args, scratch):
    if args.mode == "source":
        return [(args.procedure or "main", export(ROOT / args.source, args.procedure))]
    if args.mode == "scaling":
        generate = runpy.run_path(str(OPT / "scaling/run.py"))["generate"]
        return [(f"{kind}-{n}", generate(kind, n, scratch)) for kind in ("join", "distinct-join") for n in (16,64)]
    if args.mode == "reach":
        sys.path.insert(0,str(OPT / "scaling"))
        generators = runpy.run_path(str(OPT / "scaling/late-reach.py"))
        return [(f"{kind}-{n}", generators["graph"](kind,n,scratch))
                for kind in ("call-fanout","mixed-chain") for n in (8,32)] + [
                (f"bank-cascade-{n}", generators["cascade"](n,scratch)) for n in (8,32)]
    if args.mode == "callers":
        generate = runpy.run_path(str(OPT / "call-bounds/many_callers.py"))["build"]
        template = (OPT / "call-bounds/weave.vive").read_text()
        rows = []
        for ordinary in (False,True):
            for n in (2,8):
                name = f"{'ordinary' if ordinary else 'weave'}-{n}"
                source = scratch / (name + ".vive")
                source.write_text(generate(template, n, ordinary))
                rows.append((name,export(source,"run")))
        return rows
    if args.mode == "reference":
        weave = OPT / "call-bounds/weave.vive"
        stable = ROOT / "core/bench/algorithms/stable.vive"
        frames = [("weave-32", [weave, "run", 32, 1, 11, 18, 32]),
                  ("stable-128-mode0", [stable, "stable_run", 128, 0]),
                  ("stable-128-mode1", [stable, "stable_run", 128, 1])]
        return [(label, ["reference", *map(str, frame), "--fuel", "10000000"]) for label, frame in frames]
    if args.mode == "headers":
        suite = OPT / "loop-version"
        sys.path.insert(0, str(suite.parent))
        original = runpy.run_path(str(suite / "check.py"))
        source = (suite / "transform.vive").read_text()
        headers = {"equality": original["EQUALITY"], "inclusive": "le {i} {n} -> {body} {done}"}
        rows = []
        for label, header in headers.items():
            path = scratch / (label + ".vive")
            path.write_text(original["with_header"](source, header))
            rows.append((label, [path]))
        return rows
    if args.mode == "planning":
        generated = scratch / "scans"
        subprocess.run([sys.executable, OPT / "value-ranges/planning/generate.py", generated], check=True)
        return [(f"workers-{n}", export(generated / f"scan-{n}.vive", "run")) for n in (1, 8, 32)]
    if args.mode in ("forms", "measured"):
        suite = OPT / "call-bounds"
        sys.path.insert(0, str(suite))
        generators = runpy.run_path(str(suite / ("check_" + args.mode + ".py")))
        if args.mode == "measured":
            sources = [(storage + ("-replaced" if replace else ""), generators["program"](storage, replace))
                       for storage in ("owner", "span") for replace in (False, True)]
        else:
            forms = generators["FORMS"]
            sources = [(label, generators["program"](forms[label])) for label in ("commuted-add", "inclusive", "same-target")]
        requests = []
        for label, content in sources:
            path = scratch / (label + ".vive")
            path.write_text(content)
            requests.append((label, export(path, "run")))
        return requests
    if args.mode == "predicate":
        make = runpy.run_path(str(OPT / "byte-predicate-run/check.py"))["source"]
        source = scratch / "predicate.vive"
        source.write_text(make("low","lt byte 128",True))
        return [("ascii-run",export(source,"low"))]
    if args.mode == "endian":
        make = runpy.run_path(str(OPT / "endian-fields/check.py"))["program"]
        source = scratch / "fields.vive"
        source.write_text(make())
        names = re.findall(r"^proc (\S+) ", source.read_text(), re.MULTILINE)
        return [(name,export(source,name)) for name in names if name.endswith(("u16be","u64le"))]
    if args.mode == "placement":
        file = ROOT / "ports/defradb/native_query/borrowed.vive"
        names = ("limit_action","backward_next")
        pairs = [v for name in names for v in (name, "vive_" + name)]
        return [(name, ["export", file, name, "vive_" + name]) for name in names] + [("caller-local", ["export-local", file, *pairs])]
    if args.mode == "multi":
        file = ROOT / "ports/ffmpeg/g711.vive"
        names = ("decode_mulaw","encode_mulaw","decode_alaw","encode_alaw")
        return [(name,["export",file,name,"vive_" + name]) for name in names] + [("batch",["export-many",file,scratch / "batch",
                *(v for name in names for v in (name,"vive_"+name))])]
    if args.mode == "shapes":
        return [(f"{op}-{n}", ["family",op,str(n)]) for op in ("length","bytes") for n in (4,64)]
    raise ValueError(args.mode)


def shape_controls(work, label, vive_object, cc):
    generators = runpy.run_path(str(ROOT / "core/bench/kernels/shapes.py"))
    operation, count = label.split("-")
    n = int(count)
    objects = {"kernelC": vive_object}
    for language, suffix in (("cpp", ".cpp"), ("rust", ".rs")):
        path = work / (label + "-" + language + suffix)
        path.write_text(generators[language + "_source"](operation,n))
        obj = path.with_suffix(".o")
        command = (["clang++","-std=c++17","-O3","-fPIC","-c",path,"-o",obj] if language=="cpp"
                   else ["rustc","--crate-type=lib","--emit=obj","-Copt-level=3","-Cpanic=abort",path,
                         "--crate-name","shape_case","-o",obj])
        subprocess.run(command,check=True)
        objects[language] = obj
    darwin = platform.system() == "Darwin"
    counts = {}
    for language, obj in objects.items():
        lib = work / (label + "-" + language + (".dylib" if darwin else ".so"))
        subprocess.run([cc, "-dynamiclib" if darwin else "-shared",obj,"-o",lib],check=True)
        loaded = ctypes.CDLL(str(lib))
        entries = (ctypes.c_void_p * n).in_dll(loaded,"vive_table")
        query = ctypes.CFUNCTYPE(ctypes.c_size_t,ctypes.c_void_p,ctypes.c_size_t)
        for i, address in enumerate(entries):
            expected = 13 if operation == "length" else 13*(i+1)
            if query(address)(None,13) != expected:
                raise ValueError(f"{language} shape query {i} returned the wrong size")
        counts[language] = {"distinct_targets":len(set(entries)), "table_bytes":ctypes.sizeof(entries),
                            "object_text_bytes":text_bytes(obj), "unstripped_library_bytes":lib.stat().st_size}
    return counts


def placement_controls(work, core, cc):
    """Compare the same checked host calls with separate objects and a caller-local header."""
    names = ("limit_action", "backward_next")
    external = work / "external"
    external.mkdir(exist_ok=True)
    header = "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n"
    header += "".join(f"bool vive_{name}(const uint64_t *, size_t, uint64_t *);\n" for name in names)
    (external / "checked.h").write_text(header)
    original = OPT / "export-placement/db_host.c"
    (external / "db_host.c").write_bytes(original.read_bytes())
    flags = [cc, "-std=c11", "-O3", "-pthread", "-I", core / "runtime"]
    external_objects = [work / (name + ".o") for name in names]
    obj = external / "host.o"
    subprocess.run([*flags, "-c", external / "db_host.c", "-o", obj], check=True)
    results = {}
    for label, directory, objects in (("external", external, external_objects), ("caller-local", work, [])):
        exe = directory / "test-policies"
        subprocess.run([*flags, "-DTEST_POLICIES", directory / "db_host.c", *objects,
                        core / "runtime/runtime.c", "-o", exe], check=True)
        results[label] = int(subprocess.check_output([exe], text=True))
    return {"host_rows_checked": results, "external_host_text_bytes": text_bytes(obj),
            "external_total_text_bytes": text_bytes(obj) + sum(text_bytes(p) for p in external_objects),
            "caller_local_text_bytes": text_bytes(work / "caller-local.o")}


def frozen_arguments(core, work, label, argv, storage_directive, conventions):
    """Add the released compiler's input prelude while preserving the measured source."""
    if not storage_directive or argv[0] not in ("export", "export-local", "export-many", "reference"):
        return argv
    source = Path(argv[1])
    ordinary = True
    if source.is_relative_to(ROOT):
        relative = str(source.relative_to(ROOT))
        old_source = core.parent / relative
        if old_source.is_file():
            ordinary = "import storage" in old_source.read_text().splitlines()
        ordinary = conventions.get(relative, ordinary)
    if not ordinary:
        return argv
    entry = work / (label + "-entry.vive")
    entry.write_text(f"import storage\nimport {os.path.relpath(source, work)}\n")
    return [argv[0], entry, *argv[2:]]


def run_study(args, core, work):
    binary = core / ".lake/build/bin" / ("kernelC" if args.mode == "shapes" else "nativeC")
    if not binary.is_file():
        raise SystemExit(f"Build {binary.name} in {core} or set VIVE_BENCH_CORE.")
    work.mkdir(parents=True, exist_ok=True)
    cc = args.cc
    storage_directive = "import storage" in (core / "std/bit_reader_le.vive").read_text().splitlines()
    conventions = {}
    if storage_directive:
        for manifest in (ROOT / "benchmarks/cases").rglob("case.toml"):
            kernel = tomllib.loads(manifest.read_text())
            conventions[kernel["source"]] = kernel.get("legacy_storage", True)
    expected = {}
    if args.mode == "reference":
        suite = ROOT / "core/bench/algorithms"
        sys.path.insert(0, str(suite))
        digest = runpy.run_path(str(suite / "measure.py"))["digest"]
        weave = runpy.run_path(str(OPT / "call-bounds/check.py"))["expected"]
        expected = {"weave-32": weave("ordinary", 32, 1, 11, 18, 32),
                    "stable-128-mode0": digest("stable", 128, 0),
                    "stable-128-mode1": digest("stable", 128, 1)}
    samples = []
    jobs = downstream.inputs(ROOT, work, storage_directive) if args.mode == "downstream" else requests(args, work)
    for label, argv in jobs:
        argv = frozen_arguments(core, work, label, argv, storage_directive and args.mode not in ("scaling", "reach", "downstream"), conventions)
        unit = work / (label + (".json" if expected else ".c"))
        phases = [collect([binary, *argv], core, unit, not args.check)
                  for _ in range(1 if args.check else args.repeats)]
        guest_ir = {}
        if args.compiler_ir:
            profile = work / (label + ".callgrind")
            collect(["valgrind", "--quiet", "--tool=callgrind", "--callgrind-out-file=" + str(profile),
                     binary, *argv], core, work / (label + "-instrumented.out"), False)
            guest_ir["process_guest_Ir"] = guest_instructions(profile)
        if expected:
            outcome = json.loads(unit.read_text())
            if outcome != {"status": "ok", "result": expected[label]}:
                raise RuntimeError(f"{label}: reference returned {outcome}")
            samples.append({"input": label, "reference_samples": phases, "outcome": outcome, **guest_ir})
            continue
        units = sorted((work / "batch").glob("*.c")) if label == "batch" else [unit]
        emitted = sum(x.stat().st_size for x in units)
        if args.mode == "downstream":
            samples.append({"input": label, "compiler_samples": phases, "emitted_c_bytes": emitted,
                            "downstream": downstream.compile_samples(args, core, unit, argv[2], collect, text_bytes),
                            **guest_ir})
            continue
        target = 0
        for x in units:
            obj = x.with_suffix(".o")
            if label == "caller-local":
                (work / "checked.h").write_bytes(x.read_bytes())
                x = work / "db_host.c"
                x.write_bytes((OPT / "export-placement/db_host.c").read_bytes())
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-pthread", "-I", core / "runtime",
                            "-c", x, "-o", obj], check=True)
            target += text_bytes(obj)
        sample = {"input": label, "compiler_samples": phases, "translation_units": len(units),
                  "emitted_c_bytes": emitted, "object_text_bytes": target}
        sample.update(guest_ir)
        if label == "batch":
            for batch_unit in units:
                name = batch_unit.stem.removeprefix("vive_")
                if batch_unit.read_bytes() != (work / (name + ".c")).read_bytes():
                    raise RuntimeError(f"batch and single exports differ for {name}")
            sample["identical_single_units"] = len(units)
        if args.mode == "shapes":
            sample["shape_controls"] = shape_controls(work, label, obj, cc)
        samples.append(sample)
    record = {"study": args.mode, "compiler": binary.name, "revision": subprocess.check_output(
        ["git", "-C", core, "rev-parse", "HEAD"], text=True).strip(), "target": platform.machine(),
        "cc": subprocess.check_output([cc, "--version"], text=True).splitlines()[0], "results": samples}
    if args.mode == "downstream":
        record["application_source_revision"] = downstream.SOURCE
    if args.mode == "placement":
        record["host_controls"] = placement_controls(work, core, cc)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core",type=Path,default=Path(os.getenv("VIVE_BENCH_CORE",ROOT / "core")),
                        help="Core checkout with a built compiler and matching runtime")
    parser.add_argument("--before-core", type=Path, help="run the same study with a second built Core compiler")
    parser.add_argument("--cc", default=os.getenv("CC") or "clang")
    parser.add_argument("--downstream-cc", action="append", help="C compiler for the downstream study; defaults to Clang 18 and GCC 13")
    parser.add_argument("--downstream-cflag", action="append", default=[], help="additional C flag for a matched compiler diagnostic")
    parser.add_argument("--repeats",type=int,default=3)
    parser.add_argument("--check", "--check-only", action="store_true",help="generate and compile once without collecting time")
    parser.add_argument("--compiler-ir", action="store_true", help="count compiler-process guest instructions in a separate Valgrind run")
    parser.add_argument("--out",type=Path,help="retain emitted C, target objects and the JSON record")
    modes = ("source", "scaling", "reach", "callers", "planning", "forms", "measured", "reference", "headers",
             "predicate", "endian", "placement", "multi", "shapes", "downstream")
    parser.add_argument("mode", choices=modes)
    parser.add_argument("source", nargs="?", help="Vive path relative to the suite checkout for source mode")
    parser.add_argument("procedure", nargs="?", help="exported procedure, or omit for the whole main program")
    args = parser.parse_args()
    if (args.mode == "source") != bool(args.source):
        parser.error("source requires a Vive input path; generated studies take no path")
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-optimizer-profile-") as temp:
        work = args.out.resolve() if args.out else Path(temp).resolve()
        if args.before_core:
            record = {"study": args.mode, "compilers": {
                "before": run_study(args, args.before_core.resolve(), work / "before"),
                "after": run_study(args, args.core.resolve(), work / "after")}}
        else:
            record = run_study(args, args.core.resolve(), work)
        text = json.dumps(record, indent=2) + "\n"
        if args.out:
            (work / "profile.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
