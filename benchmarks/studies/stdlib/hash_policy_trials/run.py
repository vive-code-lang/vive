"""Compare the four recovered policy-table representations with the selected dense library."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.defradb.fifo_build import git_archive
from benchmarks.studies.stdlib.hash_policies.products import (
    DENSE, FLAGS, ISSUERS, MODES, build_lock, compiler, prepare, stage_program, version,
)
from benchmarks.studies.stdlib.hash_policies.run import functional, observe

SOURCES = json.loads((HERE / "sources.json").read_text())
ORIGINAL = json.loads((HERE / "original.json").read_text())
CHECKED = ("historical", "before", "after")
ARMS = (*CHECKED, "selected_historical", "selected_before", "selected_after", "rust", "std", "boost_flat")


def stage(args):
    spec = SOURCES[args.variant]
    base = args.cache / "precursor-sources" / spec["revision"]
    original, checked = base / "original", base / "checked"
    if not (base / "prepared").exists():
        git_archive(args.repo, spec["base"], original, *spec["files"])
        if "patch" in spec:
            subprocess.run(["git", "apply", "--no-index", "--whitespace=nowarn", HERE / spec["patch"]],
                           cwd=original, check=True)
        for path in spec["files"]:
            target = checked / path
            target.parent.mkdir(parents=True, exist_ok=True)
            data = (original / path).read_bytes()
            target.write_bytes(re.sub(rb"(?m)^import storage[ \t]*\r?\n", b"", data))
        (base / "prepared").write_text(spec["revision"] + "\n")
    name = "core/bench/hash-bound/words.vive"
    return original / name, checked / name


def programs(args, modes):
    original, checked = stage(args)
    selected = prepare(args, "unification", modes)
    if args.stage_only:
        return {}
    result = {(mode, "selected_" + arm if arm in CHECKED else arm): program
              for (mode, arm), program in selected.items()}
    driver = stage_program(args.repo, args.cache, "unification") / "history.c"
    cores = {arm: compiler(args, arm) for arm in CHECKED}
    directory = args.cache / "precursor-products" / args.variant
    directory.mkdir(parents=True, exist_ok=True)
    stamp = directory / "build.json"
    options = {"source": SOURCES[args.variant]["revision"], "cc": version(args.cc),
               "cores": {arm: [ISSUERS[arm], str(path)] for arm, path in cores.items()}, "flags": FLAGS}
    previous = json.loads(stamp.read_text()) if stamp.exists() else {}
    cached = previous.get("options") == options
    built = set(previous.get("programs", ())) if cached else set()
    if not cached and stamp.exists():
        stamp.unlink()
    for arm, core in cores.items():
        words = checked if arm == "after" else original
        for mode in modes:
            stem = f"{mode}-{arm}"
            program = directory / stem
            if stem not in built or not program.exists():
                unit = directory / (stem + ".c")
                with unit.open("wb") as output:
                    subprocess.run([core / ".lake/build/bin/nativeC", "export", words, mode, "vive_history"],
                                   stdout=output, check=True)
                inputs = [unit, driver]
                if arm != "historical":
                    inputs.append(core / "runtime/runtime.c")
                subprocess.run([args.cc, *FLAGS, "-std=c11", "-DPROFILE", "-I", core / "runtime",
                                *inputs, "-o", program], check=True)
                built.add(stem)
            result[mode, arm] = program
    stamp.write_text(json.dumps({"options": options, "programs": sorted(built)}, indent=2) + "\n")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=SOURCES)
    parser.add_argument("--full", action="store_true", help="all eight original input shapes")
    parser.add_argument("--functional", action="store_true", help="grade the 672 ordinary inputs per provider")
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-hash-policy-history")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC") or shutil.which("clang-18") or "clang")
    parser.add_argument("--cxx", default=os.environ.get("CXX") or shutil.which("clang++-18") or "clang++")
    parser.add_argument("--rustc", default=os.environ.get("RUSTC") or "rustc")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    for arm in CHECKED:
        parser.add_argument("--" + arm + "-core", type=Path)
    args = parser.parse_args()
    archive = ORIGINAL[args.variant]
    if args.history:
        print(json.dumps(archive, indent=2))
        return
    args.cache = args.cache.resolve()
    rows = archive["rows"]
    if not args.full:
        rows = [row for row in rows if row["case"] in ("rotate_map", "constant_set") and row["reserve"] == 1]
    modes = MODES if args.functional else sorted({row["case"] for row in rows})
    start = time.monotonic()
    with build_lock(args.cache):
        products = programs(args, modes)
    if args.stage_only:
        print(args.cache / "precursor-sources" / SOURCES[args.variant]["revision"])
        return
    args.work = (args.work or Path(tempfile.mkdtemp(prefix="vive-hash-precursor-"))).resolve()
    args.work.mkdir(parents=True, exist_ok=True)
    grade = functional(products) if args.functional else 0

    def run(job):
        row, arm = job
        archived = {"historical": row["vive"], "std": row["std"], "boost_flat": row["boost_flat"]}
        checked = {**row, "instructions": {arm: archived.get(arm)}}
        result = observe(args, args.variant, checked, arm, products[row["case"], arm])
        if result.get("original_Ir") is None:
            result.pop("original_Ir", None)
        return result

    with ThreadPoolExecutor(args.jobs) as pool:
        samples = list(pool.map(run, ((row, arm) for row in rows for arm in ARMS)))
    report = {"representation": SOURCES[args.variant], "selected_library": DENSE,
              "issuers": {arm: ISSUERS[arm] for arm in CHECKED},
              "functional_outputs": grade, "elapsed_seconds": time.monotonic() - start, "rows": samples}
    out = args.work / "report.json"
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(samples)} graded profiles, {grade} ordinary functional outputs")
    print(out)


if __name__ == "__main__":
    main()
