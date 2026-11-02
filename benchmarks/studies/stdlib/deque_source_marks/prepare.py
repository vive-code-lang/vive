#!/usr/bin/env python3
"""Restore the measured deque sources and link their actual Clang, Rust and Vive programs."""
import argparse
from functools import cache
import gzip
import importlib.util
import io
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import issuer_lock
from oracle import retained, retention_cases


@cache
def graph():
    with gzip.open(HERE / "sources.json.gz", "rt") as source:
        return json.load(source)


def base(cache_dir):
    return cache_dir.resolve() / "historical" / "deque-source-marks"


def public_bytes(repo, requests):
    if not requests:
        return {}
    names = ["%s:%s" % tuple(value) for value in requests.values()]
    reply = subprocess.check_output(["git", "-C", repo, "cat-file", "--batch"],
                                    input=("\n".join(names) + "\n").encode())
    stream = io.BytesIO(reply)
    bodies = {}
    for key, name in zip(requests, names, strict=True):
        header = stream.readline().split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"Missing public Git witness {name} in {repo}")
        bodies[key] = stream.read(int(header[2]))
        stream.readline()
    return bodies


def stage_tree(repo, parent, revision):
    target = parent / revision
    with issuer_lock(target):
        if target.is_dir():
            return target
        files = graph()["revisions"][revision]
        blobs = graph()["blobs"]
        requests = {key: blobs[key]["git"] for key in dict.fromkeys(files.values()) if "git" in blobs[key]}
        public = public_bytes(repo, requests)
        with tempfile.TemporaryDirectory(dir=parent) as temporary:
            tree = Path(temporary) / "source"
            patches = []
            for name, key in files.items():
                spec = blobs[key]
                path = tree / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(public[key] if key in public else spec["text"].encode())
                if "patch" in spec:
                    patches.append(f"--- a/{name}\n+++ b/{name}\n" + spec["patch"])
            if patches:
                apply_patch(tree, "".join(patches).encode(), "--no-index", "--whitespace=nowarn")
            tree.rename(target)
    return target


def execute(argv, **kwargs):
    return subprocess.check_output(argv, env=os.environ | {"LD_BIND_NOW": "1"}, **kwargs)


def module(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def compile_retention(args, fixture, core, out):
    bench = fixture / "core/bench/deque-filter"
    client = module(bench / "client.py")
    native = core / ".lake/build/bin/nativeC"
    flags = ["-O3", "-march=x86-64-v3"]
    execute([args.cc, *flags, "-c", HERE / "main.c", "-o", out / "main.o"])
    for kind in ("word", "owner"):
        work = out / kind
        work.mkdir()
        source = client.make(work, kind, direct=True)
        unit = execute([native, "export", source, "retained", "vive_retained"], text=True)
        (work / "unit.c").write_text(unit)
        worker = fixture / "core/bench/slice-match/query-only/Worker.lean"
        name = execute([args.lake, "env", "lean", "--run", worker, source, "retained", "filter_trace"],
                       cwd=core, text=True).strip()
        old = "static inline bool " + name + "("
        if unit.count(old) != 2:
            raise ValueError(f"The original predicate worker {name} could not be outlined")
        outlined = unit.replace(old, "__attribute__((noinline)) bool xatu_filter(").replace(name + "(", "xatu_filter(")
        (work / "outlined.c").write_text(outlined)
        definitions = ["-DOWNED"] if kind == "owner" else []
        for arm, compiler, source_file, options in (
                ("vive", args.cc, work / "outlined.c", ["-std=c11", "-I", core / "runtime"]),
                ("clang", args.cxx, bench / "cost.cpp", ["-std=c++20", "-stdlib=libstdc++"])):
            obj = work / (arm + ".o")
            execute([compiler, *flags, *options, *definitions, "-c", source_file, "-o", obj])
            execute([compiler, obj, out / "main.o", "-ldl", "-lm", "-pthread", "-o", work / arm])
        owned = ["--cfg", "owned"] if kind == "owner" else []
        archive = work / "stock.a"
        execute([args.rustc, "--edition=2021", "--crate-type", "staticlib", "-C", "opt-level=3",
                 "-C", "target-cpu=x86-64-v3", "-C", "panic=abort", *owned, bench / "cost.rs", "-o", archive])
        execute([args.cc, out / "main.o", archive, "-ldl", "-lpthread", "-lm", "-o", work / "rust"])
    controls, references = [], []
    for kind in ("word", "owner"):
        work = out / kind
        for size in (0, 1, 7, 32, 4096, 65536):
            for case in retention_cases(size):
                argv = list(map(str, case))
                expected = retained(*case)
                for arm in ("vive", "clang", "rust"):
                    actual = int(execute([work / arm, *argv]))
                    if actual != expected:
                        raise ValueError((kind, arm, case, actual, expected))
                    controls.append([kind, arm, case, actual])
                if size in (0, 7):
                    answer = json.loads(execute([native, "reference", work / "trace.vive", "retained", *argv,
                                                 "--fuel", "1000000"]))
                    if answer != {"status": "ok", "result": expected}:
                        raise ValueError((kind, case, answer, expected))
                    references.append([kind, case, answer])
    (out / "checks.json").write_text(json.dumps(dict(controls=controls, references=references)) + "\n")



def compile_walk(args, stage, fixture, core, out):
    rotation = "rotation" in stage
    paired = stage == "paired-cost"
    bench = fixture / "core/bench" / ("deque-contiguous" if rotation else "deque-mut")
    stem = "measure_runs" if paired else "measure"
    entry, symbol = (("contiguous_words", "vive_contiguous_words") if rotation else
                     ("walk_runs", "vive_runs_walk") if paired else ("walk_words", "vive_deque_walk"))
    lib = "contiguous" if rotation else "walk"
    src = bench / (stem + ".vive")
    unit = out / (lib + ".c")
    unit.write_bytes(execute([core / ".lake/build/bin/nativeC", "export", src, entry, symbol,
                              "--trust-foreign-module", src]))
    marker = fixture / "core/bench/typed-slice-loans/lexical/rotation_meter.c" if rotation else bench / "marker.c"
    objects = []
    for name, source_file in ((lib, unit), ("meter" if rotation else "marker", marker)):
        obj = out / (name + ".o")
        execute([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", core / "runtime", "-c", source_file, "-o", obj])
        objects.append(obj)
    execute(["ar", "rcs", out / ("lib" + lib + ".a"), *objects])
    flags = (["--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3"] if rotation else
             ["--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker=" + args.cc])
    library = str(out) if rotation else "native=" + str(out)
    execute([args.rustc, *flags, bench / (stem + ".rs"), "-L", library, "-l", "static=" + lib, "-o", out / "client"])


def products(args, stage):
    location = base(args.cache)
    role = graph()["stages"][stage]
    source = role.get("fixture", role.get("source"))
    revision = role.get("compiler", role.get("issuer"))
    fixture = stage_tree(args.repo, location / "sources", source)
    core = (args.issuer_root / revision / "core" if args.issuer_root else
            stage_tree(args.repo, location / "sources", revision) / "core")
    target = location / "products" / stage
    with issuer_lock(target):
        if target.is_dir():
            return target
        with issuer_lock(core.parent):
            if not (core / ".lake/build/bin/nativeC").is_file():
                if revision == "cceb734c70130e20768c0e104f7b8a44f09e98c1":
                    # This issuer writes Primitive.olean before its parent exists in a parallel cold build.
                    (core / ".lake/build/lib/lean/Vive/Values/Reference").mkdir(parents=True, exist_ok=True)
                subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
        out = Path(tempfile.mkdtemp(dir=target.parent))
        try:
            if "operation" in role:
                compile_retention(args, fixture, core, out)
            else:
                compile_walk(args, stage, fixture, core, out)
            out.rename(target)
        finally:
            if out.is_dir():
                shutil.rmtree(out)
    return target


def arguments(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    parser.add_argument("--issuer-root", type=Path, help="existing original <revision>/core compiler trees")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["all", *graph()["stages"]])
    parser.add_argument("--stage-only", action="store_true")
    arguments(parser)
    args = parser.parse_args()
    stages = list(graph()["stages"]) if args.stage == "all" else [args.stage]
    if args.stage_only:
        revisions = {r.get(k) for s in stages for r in (graph()["stages"][s],)
                     for k in ("fixture", "source", "compiler", "issuer") if r.get(k)}
        for revision in sorted(revisions):
            stage_tree(args.repo, base(args.cache) / "sources", revision)
        print(f"Restored {len(revisions)} historical revisions")
    else:
        for stage in stages:
            print(products(args, stage), flush=True)


if __name__ == "__main__":
    main()
