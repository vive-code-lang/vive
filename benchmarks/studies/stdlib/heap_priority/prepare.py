"""Reissue the seven original priority-heap callers with their measured controls."""
import gzip
from importlib import import_module
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.studies.stdlib.vectors.octet_instructions.prepare import storage_input
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

SOURCES = json.loads((HERE / "sources.json").read_text())
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}


def source(args):
    target = args.cache / "sources"
    with issuer_lock(target):
        if not target.exists():
            with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                stage = Path(temporary) / "sources"
                parent = stage / "parent"
                parent.mkdir(parents=True)
                archive(args.repo, SOURCES["public_base"], SOURCES["base_files"], parent)
                apply_patch(parent, HERE / "parent.patch")
                selected = stage / "candidate"
                shutil.copytree(parent, selected)
                apply_patch(selected, HERE / "candidate.patch")
                stage.rename(target)
    return target


def modules(trees):
    sys.path.insert(0, str(trees / "candidate/core"))
    algorithms = import_module("bench.algorithms.measure")
    oracles = {}
    for group, kinds in SOURCES["roots"].items():
        digest = import_module("bench." + group + ".measure").digest
        oracles.update(dict.fromkeys(kinds, digest))
    return algorithms, oracles


def issuer(args, role):
    core = getattr(args, role + "_core")
    if core is None:
        if role == "historical":
            core = prepare_core(args.repo, args.issuer_cache, SOURCES["issuer"], base=SOURCES["issuer_base"],
                                patch=HERE / "issuer.patch")
        else:
            core = prepare_core(args.repo, args.issuer_cache, FROZEN[role])
    with issuer_lock(core / ".lake/build/priority-heap-nativeC"):
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def products(args, trees, algorithms, include_frozen):
    frozen_product = args.cache / "frozen"
    if not include_frozen and frozen_product.is_dir():
        return frozen_product
    target = frozen_product if include_frozen else args.cache / "historical"
    with issuer_lock(target):
        if target.exists():
            return target
        original = issuer(args, "historical")
        frozen = {role: issuer(args, role) for role in FROZEN} if include_frozen else {}
        issued = json.load(gzip.open(HERE / "issued.json.gz", "rt"))
        algorithms.CORE = original
        os.environ.update(CC=args.cc, CXX=args.cxx, RUSTC=args.rustc or subprocess.check_output(
            ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip())
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            stage = Path(temporary) / "products"
            stage.mkdir()
            for group, kinds in SOURCES["roots"].items():
                groupdir = stage / group
                groupdir.mkdir()
                relative = Path("core/bench") / group
                selected = trees / "candidate" / relative
                algorithms.build(groupdir, original / ".lake/build/bin", selected, kinds)
                for kind in kinds:
                    if (groupdir / (kind + ".c")).read_text() != issued[kind + ".c"]:
                        raise ValueError(("candidate export differs", kind))
                    for arm, core in {"previous": original, **frozen}.items():
                        root = trees / ("parent" if arm == "previous" else "candidate")
                        entry = storage_input(root, root / relative / (kind + ".vive"), groupdir, arm == "after")
                        body = algorithms.run(core / ".lake/build/bin/nativeC", "export", entry,
                                              kind + "_run", "vive_" + kind).stdout
                        name = kind + "-" + arm
                        if arm == "previous" and body != issued[name + ".c"]:
                            raise ValueError(("parent export differs", kind))
                        unit = groupdir / (name + ".c")
                        unit.write_text(body)
                        obj = groupdir / (name + ".o")
                        algorithms.run(args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-DVIVE_OBSERVE=0",
                                       "-I", core / "runtime", "-c", unit, "-o", obj)
                        for suffix in ("", "-audit"):
                            clock = groupdir / (kind + "-vive" + suffix + "-clock.o")
                            audit = [groupdir / "audit.o"] if suffix else []
                            algorithms.run(args.cc, clock, *audit, obj, "-pthread", "-lm", "-ldl",
                                           "-o", groupdir / (name + suffix))
            stage.rename(target)
    return target


def arguments(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/priority-heap")
    parser.add_argument("--issuer-cache", type=Path)
    for role in ("historical", *FROZEN):
        parser.add_argument("--" + role + "-core", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC"))
    parser.add_argument("--lake", default=os.environ.get("VIVE_BENCH_LAKE", "lake"))
