"""Measure and join the original retained hash-table clear and lifecycle clocks."""
import argparse
import csv
import gzip
import importlib.util
from itertools import product
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import ROOT, pin_directory, pins, stage

REGION = Path("core/bench/hash-storage/region")
BOUNDED = [
    ("map_word", 4096, 0, "clock-first"),
    ("map_word", 65536, 1, "kernel-first"),
    ("set_word", 4096, 1, "clock-first"),
    ("map_owner", 4096, 3, "kernel-first"),
    ("set_owner", 65536, 1, "kernel-first"),
    ("set_owner", 4096, 4, "clock-first"),
]


def load_operator(source, name):
    path = source / REGION / (name + ".py")
    spec = importlib.util.spec_from_file_location("joined_hash_" + name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_tsv(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def historical(source):
    directory = source / REGION / "results"
    original = json.loads((directory / "qualification.json").read_bytes())
    actual = load_operator(source, "replay").replay(directory)
    assert all(original[k] == v for k, v in actual.items())
    with gzip.open(directory / "region-samples.jsonl.gz", "rt") as joined:
        samples = [json.loads(line) for line in joined]
    assert len(samples) == actual["samples"] and all(0 < r["elapsed_ns"] <= r["lifetime_ns"] for r in samples)
    return {"mode": "historical", "source": pins()["source"], "qualification": actual,
            "lifetime": read_tsv(directory / "lifetime-ratios.tsv"),
            "clear": read_tsv(directory / "region-ratios.tsv")}


def cpp_build(args, source, op, out):
    objects = {"word": out / "cpp-word.o", "owner": out / "cpp-owner.o"}
    flags = [args.cxx, "-std=c++20", "-O3", "-march=x86-64-v3"]
    subprocess.run([*flags, "-c", source / "cpp/clock.cpp", "-o", objects["word"]], check=True)
    subprocess.run([*flags, "-DHASH_REGION", "-c", source / "cpp/storage.cpp", "-o", objects["owner"]], check=True)
    for kind, layout in product(op.KINDS, op.LAYOUTS):
        symbol = "run_" + kind
        obj = objects[kind.split("_")[1]]
        driver = out / (kind + "-rust-driver.o")
        inputs = [driver, out / "clock.o", obj] if layout == "clock-first" else [obj, out / "clock.o", driver]
        subprocess.run([args.cxx, "-Wl,-u," + symbol, *inputs, "-pthread", "-lm", "-ldl",
                        "-o", out / f"{kind}-cpp-{layout}"], check=True)
    events = out / "cpp-control-intervals"
    events.mkdir()
    controls = []
    for kind, n, mode, layout in product(op.KINDS, (0, 1, 4, 17, *op.SIZES), op.MODES, op.LAYOUTS):
        process = subprocess.Popen([out / f"{kind}-cpp-{layout}", str(n), str(mode), "3"],
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                   env={**os.environ, "VIVE_CLEAR_INTERVALS": str(events)})
        stdout, stderr = process.communicate()
        digest, lifetime = map(int, stdout.split())
        count, clear = map(int, (events / f"{process.pid}.tsv").read_text().split())
        assert process.returncode == 0 and not stderr and digest == 3 * op.model(n, mode)[0] % (1 << 64)
        assert count == 3 and 0 < clear <= lifetime
        controls.append([kind, n, mode, layout, process.pid, digest, count, clear, lifetime])
    (out / "cpp-controls.json").write_text(json.dumps(controls) + "\n")
    return len(controls)


def prepare_products(args, source, op):
    out = args.cache / "products"
    if (out / "build.json").is_file():
        return out
    core = source / "core"
    if not (core / ".lake/build/bin/nativeC").is_file():
        lake = shutil.which(args.lake) or args.lake
        env = {**os.environ, "PATH": str(Path(lake).resolve().parent) + os.pathsep + os.environ["PATH"]}
        with (args.cache / "lake.log").open("w") as log:
            subprocess.run([lake, "build", "nativeC"], cwd=core, env=env, stdout=log,
                           stderr=subprocess.STDOUT, check=True)
    rust = args.rustc or subprocess.check_output(
        ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip()
    if not subprocess.check_output([rust, "--version"], text=True).startswith("rustc 1.88.0 "):
        raise ValueError("The retained Rust subjects use rustc 1.88.0.")
    git_dir = pin_directory(args.repo, args.cache)
    with tempfile.TemporaryDirectory(dir=args.cache, prefix="hash-build-") as temporary:
        folder = Path(temporary) / "products"
        rust_wrapper = Path(temporary) / "rustc"
        remap = str(folder) + "=/tmp/xatu-clear-region-clock"
        rust_wrapper.write_text("#!/bin/sh\nexec " + shlex.quote(str(rust)) + " --remap-path-prefix " +
                                shlex.quote(remap) + ' "$@"\n')
        rust_wrapper.chmod(0o755)
        with patch.dict(os.environ, {"CC": args.cc, "RUSTC": str(rust_wrapper), "GIT_DIR": str(git_dir)}):
            op.build(folder)
            op.controls(folder)
        original = json.loads((folder / "environment.json").read_bytes())
        assert original["source"] == pins()["source"]
        cpp_controls = cpp_build(args, source, op, folder)
        facts = {"original": original, "original_products": 16,
                 "original_three_call_controls": len(list((folder / "control-intervals").glob("*.tsv"))),
                 "cpp_word_source": pins()["cpp_word"], "cpp_owner_source": pins()["cpp"], "cpp_products": 8, "cpp_three_call_controls": cpp_controls,
                 "cxx": subprocess.check_output([args.cxx, "--version"], text=True).splitlines()[0]}
        (folder / "build.json").write_text(json.dumps(facts, indent=2) + "\n")
        folder.rename(out)
    return out


def observe(op, products, directory, cases, cpu, target, cpp):
    directory.mkdir(parents=True)
    intervals = directory / "intervals"
    intervals.mkdir()
    arms = {**op.ARMS, "cpp": 0} if cpp else op.ARMS
    for kind, arm, layout in product(op.KINDS, arms, op.LAYOUTS):
        name = f"{kind}-{arm}-{layout}"
        (directory / name).symlink_to(products / name)
    with patch.dict(os.environ, {"VIVE_CLEAR_INTERVALS": str(intervals)}):
        op.measure(directory, cpu, cases, lambda _, n, mode: op.model(n, mode)[0], target,
                   modes=arms, seed=op.SEED, name="lifetime", per_arm_time=True)
    op.write_ratios(directory, "lifetime")
    op.grade(directory)
    (directory / "region-groups.jsonl").symlink_to("lifetime-groups.jsonl")
    if cpp:
        for name in ("region", "lifetime"):
            op.write_ratios(directory, name, baseline="cpp")
    raw = [json.loads(line) for line in (directory / "region-samples.jsonl").read_text().splitlines()]
    groups = [json.loads(line) for line in (directory / "lifetime-groups.jsonl").read_text().splitlines()]
    accepted = [g for g in groups if g["accepted"]]
    good = {pid for g in accepted for pid in g["pids"]}
    subjects = [r for r in raw if r["pid"] in good]
    facts = {"cells": len(cases), "arms": list(arms), "pilots": sum(r["phase"] == "pilot" for r in raw),
             "joined_children": len(raw), "paired_attempts": len(groups), "admitted_groups": len(accepted),
             "clear_intervals": sum(r["repeats"] for r in raw),
             "min_accepted_cpu_wall": min(r["cpu_wall"] for r in subjects),
             "max_accepted_sibling_ticks": max(r["sibling_ticks"] for r in subjects)}
    scores = {name: read_tsv(directory / (name + "-ratios.tsv")) for name in ("region", "lifetime")}
    if cpp:
        scores.update({name + "_cpp": read_tsv(directory / (name + "-cpp-ratios.tsv"))
                       for name in ("region", "lifetime")})
    return {"qualification": facts, **scores, "raw": str(directory)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/hash-storage-joined")
    p.add_argument("--history", action="store_true")
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--build-only", action="store_true")
    p.add_argument("--products", type=Path)
    p.add_argument("--full", action="store_true", help="Original 64 cells and 175 ms per-arm calibration")
    p.add_argument("--all-cells", action="store_true", help="All 64 cells at the bounded 30 ms target")
    p.add_argument("--comparison", choices=("original", "cpp", "both"))
    p.add_argument("--cpu", type=int)
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    p.add_argument("--cc", default=os.environ.get("CC", shutil.which("clang-18") or "clang"))
    p.add_argument("--cxx", default=os.environ.get("CXX", shutil.which("clang++-18") or "clang++"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC"))
    p.add_argument("--out", type=Path, help="New directory for raw process, group and interval records")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    source = stage(args.repo, args.cache)
    if args.history:
        result = historical(source)
    elif args.stage_only:
        result = {"mode": "public sources", "root": str(source), "source": pins()["source"]}
    else:
        op = load_operator(source, "measure")
        products = args.products.resolve() if args.products else prepare_products(args, source, op)
        if args.build_only:
            result = json.loads((products / "build.json").read_bytes())
        else:
            selected = list(product(op.KINDS, op.SIZES, op.MODES, op.LAYOUTS)) if args.full or args.all_cells else BOUNDED
            root = args.out or Path(tempfile.mkdtemp(prefix="vive-hash-joined-"))
            comparison = args.comparison or ("original" if args.full else "both")
            cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
            result = {"mode": "original schedule" if args.full else "bounded", "source": pins()["source"],
                      "products": "supplied" if args.products else "public source"}
            if comparison in ("original", "both"):
                result["original_roles"] = observe(op, products, root / "original", selected, cpu,
                                                   175 if args.full else 30, False)
            if comparison in ("cpp", "both"):
                result["fresh_cpp_control"] = observe(op, products, root / "cpp-control", selected, cpu,
                                                      175 if args.full else 30, True)
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
