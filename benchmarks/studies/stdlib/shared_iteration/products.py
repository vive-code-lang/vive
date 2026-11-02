"""Stage the original iterator programs and issue each library with its selected compiler."""

from pathlib import Path
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch, source_cache
from benchmarks.studies.defradb.fifo_build import git_archive
from benchmarks.studies.stdlib.hash_policies.products import build_lock, compiler, version

FAMILIES = ("deque", "map", "set")
PERF = Path("core/bench/shared-iteration/perf")
HASH = ROOT / "benchmarks/cases/stdlib/hash/std_hash_common"
X86 = platform.machine() in ("x86_64", "amd64")
CFLAGS = ["-O3", *(["-march=x86-64-v3"] if X86 else [])]
RUSTFLAGS = ["--edition=2021", "-Copt-level=3", *(["-Ctarget-cpu=x86-64-v3"] if X86 else [])]


def stage(repo, cache, role):
    spec = json.loads((HERE / "sources.json").read_text())[role]
    target = cache / "sources" / spec["revision"] / role
    if target.is_dir():
        return target
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
        root = Path(scratch) / "tree"
        replacements = spec.get("files_from", {})
        covered = set(spec.get("added", ())).union(*replacements.values())
        git_archive(repo, spec["base"], root, *(p for p in spec["files"] if p not in covered))
        for revision, paths in replacements.items():
            git_archive(repo, revision, root, *paths)
        if "patch" in spec:
            apply_patch(root, HERE / spec["patch"], "--whitespace=nowarn")
        root.rename(target)
    return target


def checked_source(source, cache):
    target = cache / "checked" / source.parent.name
    if not target.is_dir():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
            tree = Path(scratch) / "tree"
            for file in source.rglob("*.vive"):
                output = tree / file.relative_to(source)
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(re.sub(rb"(?m)^import storage[ \t]*\r?\n", b"", file.read_bytes()))
            tree.rename(target)
    return target


def historical_compiler(args):
    if args.historical_core:
        return args.historical_core.resolve()
    core = stage(args.repo, args.cache, "issuer") / "core"
    if not args.stage_only and not (core / ".lake/build/bin/nativeC").is_file():
        lake = shutil.which(args.lake) or args.lake
        env = os.environ.copy()
        env["PATH"] = str(Path(lake).resolve().parent) + os.pathsep + env["PATH"]
        subprocess.run([lake, "build", "nativeC"], cwd=core, env=env, check=True)
    return core


def link_clock(args, clock, objects, output, *, cxx=False):
    command = [args.rustc, *RUSTFLAGS, clock, *("-Clink-arg=" + str(obj) for obj in objects)]
    if cxx:
        command.append("-Clink-arg=" + ("-lc++" if sys.platform == "darwin" else "-lstdc++"))
    subprocess.run([*command, "-o", output], check=True)


def build_native(args, role, source, inputs, core, *, treatment=None):
    folder = args.cache / "products" / source.parent.name / (treatment or role)
    folder.mkdir(parents=True, exist_ok=True)
    cc = args.gcc if role == "historical" else args.cc
    options = {"source": source.parent.name, "core": str(core), "cc": version(cc),
               "rustc": version(args.rustc), "cflags": CFLAGS, "rustflags": RUSTFLAGS}
    stamp, program = folder / "build.json", folder / "clock"
    if program.is_file() and stamp.is_file() and json.loads(stamp.read_text()) == options:
        return program
    native = core / ".lake/build/bin/nativeC"
    runtime = source / "core/runtime" if role == "historical" else core / "runtime"
    objects = []
    for family in FAMILIES:
        unit, obj = folder / (family + ".c"), folder / (family + ".o")
        with unit.open("wb") as out:
            subprocess.run([native, "export", inputs / PERF / (family + ".vive"),
                            "perf_" + family, "vive_" + family], stdout=out, check=True)
        subprocess.run([cc, *CFLAGS, "-std=c11", "-I", runtime, "-c", unit, "-o", obj], check=True)
        objects.append(obj)
    if role != "historical":
        obj = folder / "runtime.o"
        subprocess.run([cc, *CFLAGS, "-std=c11", "-I", runtime, "-c", runtime / "runtime.c",
                        "-o", obj], check=True)
        objects.append(obj)
    link_clock(args, source / PERF / "clock.rs", objects, program)
    stamp.write_text(json.dumps(options, indent=2) + "\n")
    return program


def build_cpp(args, source):
    folder = args.cache / "products" / source.parent.name / "cpp"
    folder.mkdir(parents=True, exist_ok=True)
    options = {"clock": source.parent.name, "cxx": version(args.cxx), "rustc": version(args.rustc),
               "cflags": CFLAGS, "rustflags": RUSTFLAGS}
    stamp, program = folder / "build.json", folder / "clock"
    if program.is_file() and stamp.is_file() and json.loads(stamp.read_text()) == options:
        return program
    objects = []
    controls = (("deque", HERE / "deque.cpp"), ("map", ROOT / "core/bench/slot-search/map.cpp"),
                ("set", HASH / "slot_set.cpp"))
    for family, path in controls:
        obj = folder / (family + ".o")
        subprocess.run([args.cxx, *CFLAGS, "-std=c++20", "-Dcpp_" + family + "=vive_" + family,
                        "-I", HASH, "-I", ROOT / "core/bench/map-filter", "-c", path, "-o", obj], check=True)
        objects.append(obj)
    link_clock(args, source / PERF / "clock.rs", objects, program, cxx=True)
    stamp.write_text(json.dumps(options, indent=2) + "\n")
    return program


def map_scan_source(checked, cache):
    target = cache / "controls" / checked.name / "map-scan"
    if not target.is_dir():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
            tree = Path(scratch) / "tree"
            shutil.copytree(checked, tree)
            apply_patch(tree, HERE / "map-scan.patch", "--whitespace=nowarn")
            tree.rename(target)
    return target


def prepare(args):
    specs = json.loads((HERE / "sources.json").read_text())
    roles = ["program" if args.library == "original" else "integrated"]
    if args.mode == "historical":
        roles.append("issuer")
    probes = [(args.cache / "sources" / specs[r]["revision"] / r, HERE / specs[r]["patch"])
              for r in roles if "patch" in specs[r]]
    if args.mode == "cursor":
        probes.append((args.cache / "controls" / specs[roles[0]]["revision"] / "map-scan", HERE / "map-scan.patch"))
    args.cache = source_cache(args.cache, "shared-iteration", probes)
    with build_lock(args.cache):
        source = stage(args.repo, args.cache, "program" if args.library == "original" else "integrated")
        if args.mode == "historical":
            core = historical_compiler(args)
            if args.stage_only:
                return source, {}
            clock = build_native(args, "historical", source, source, core)
            return source, {arm: (clock, arm) for arm in ("typed", "raw", "rust")}
        checked = checked_source(source, args.cache)
        if args.mode == "cursor":
            core = compiler(args, "after", build=not args.stage_only)
            changed = map_scan_source(checked, args.cache)
            if args.stage_only:
                return source, {}
            grouped = build_native(args, "after", source, checked, core)
            scan = build_native(args, "after", source, changed, core, treatment="map-scan")
            return source, {"grouped": (grouped, "typed"), "scan": (scan, "typed"), "raw": (grouped, "raw"),
                            "rust": (grouped, "rust"), "cpp": (build_cpp(args, source), "typed")}
        cores = {role: compiler(args, role, build=not args.stage_only) for role in ("before", "after")}
        if args.stage_only:
            return source, {}
        result = {}
        for role, core in cores.items():
            clock = build_native(args, role, source, checked if role == "after" else source, core)
            for treatment in ("typed", "raw"):
                result[role + "_" + treatment] = clock, treatment
        result["rust"] = result["after_typed"][0], "rust"
        result["cpp"] = build_cpp(args, source), "typed"
        return source, result
