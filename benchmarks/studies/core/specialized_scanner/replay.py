"""Run the specialized Lean frame scanner and its original ELF placement controls."""
import argparse
from contextlib import redirect_stdout
import csv
import ctypes
import fcntl
from functools import partial
import importlib.util
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.footprints.objects import git_files

REVISION = "8cb74983647a1341e257ec33123ff6dbe4146624"
SOURCES = ["core/ScanMain.lean", "core/Vive/Scan.lean", "core/lakefile.toml",
           "core/lake-manifest.json", "core/lean-toolchain", "core/bench/scanner"]
COHORTS = ("index", "placement", "timings")


def table(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def prepare(args):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    source = cache / "source"
    products = cache / "products"
    products.mkdir(exist_ok=True)
    record = products / "build.json"
    with (cache / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        operator = source / "core/bench/scanner/run.py"
        if not operator.exists():
            git_files(args.repo, REVISION, SOURCES, source)
        spec = importlib.util.spec_from_file_location("historical_frame_scanner", operator)
        original = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(original)
        if args.rebuild or not record.exists():
            compilers = {"lake": args.lake, "clang": args.cc, "clang++": args.cxx, "rustc": args.rustc}
            old_path = os.environ["PATH"]
            with tempfile.TemporaryDirectory(dir=cache) as links:
                for name, program in compilers.items():
                    resolved = shutil.which(program)
                    if resolved is None:
                        raise FileNotFoundError(program)
                    (Path(links) / name).symlink_to(resolved)
                os.environ["PATH"] = str(links) + os.pathsep + old_path
                try:
                    original.build(products)
                    versions = {
                        name: subprocess.check_output([name, "-vV" if name == "rustc" else "--version"],
                                                      cwd=source / "core", text=True).strip()
                        for name in (*compilers, "ld")
                    }
                finally:
                    os.environ["PATH"] = old_path
            record.write_text(json.dumps({"revision": REVISION, "toolchains": versions}, indent=2) + "\n")
    return original, products, json.loads(record.read_text())


def open_products(original, products):
    libs = {}
    sizes = {}
    word = ctypes.c_size_t
    for layout in original.LAYOUTS:
        sizes[layout] = {}
        for language in original.LANGS:
            path = products / f"{layout}-{language}.so"
            dll = ctypes.CDLL(str(path))
            dll.vive_scan.argtypes = [ctypes.c_void_p, word]
            dll.repeat_scan.argtypes = [ctypes.c_void_p, word, word]
            dll.repeat_batch.argtypes = [ctypes.POINTER(original.Slice), word, word]
            dll.vive_scan.restype = dll.repeat_scan.restype = dll.repeat_batch.restype = word
            role = "rolling" if language == "vive" else language
            libs[layout, role] = dll
            symbols = subprocess.check_output(["nm", "-D", "-S", path], text=True)
            sections = subprocess.check_output(["size", "-A", path], text=True)
            address, extent = re.search(r"^(\w+) (\w+) T vive_scan$", symbols, re.M).groups()
            sizes[layout][role] = {
                "address": int(address, 16), "scanner_bytes": int(extent, 16),
                "linked_text": int(re.search(r"^\.text\s+(\d+)", sections, re.M)[1]),
                "stripped_shared_object": path.stat().st_size,
            }
    return libs, sizes


def frames(original, libs, artifacts):
    fixtures, calls = {}, {}
    for name, headers, packets in original.samples():
        batch = (original.Slice * len(packets))(*(original.Slice(p, len(p)) for p in packets))
        answers = [original.reference(p) for p in packets]
        fixtures[name] = {"headers": headers, "bytes": sum(map(len, packets)),
                          "packet_lengths": list(map(len, packets)), "packet_results": answers}
        if artifacts:
            tape = artifacts / name
            tape.mkdir(parents=True, exist_ok=True)
            for i, packet in enumerate(packets):
                (tape / f"{i}.bin").write_bytes(packet)
        for (layout, role), dll in libs.items():
            if [dll.vive_scan(p, len(p)) for p in packets] != answers:
                raise ValueError(f"{layout} {role} failed the original {name} packets")
            calls[name, layout, role] = (partial(dll.repeat_scan, packets[0], len(packets[0]))
                                         if len(packets) == 1 else partial(dll.repeat_batch, batch, len(packets)))
    return fixtures, calls


def schedule(original, cohort, fixtures, full):
    rows = table(original.HERE / "evidence" / (cohort + ".tsv"))
    known = {"cpp", "rust", "index", "rolling"}
    authored = {key[:-3] for key in rows[0] if key.endswith("_ns")} - known
    for row in rows:
        if not full and int(row["block"]) != 0:
            continue
        name = row["case"]
        layout = row.get("layout", "caller_first").replace("wrapper_first", "caller_first")
        order = [("index" if cohort == "index" else "rolling") if arm in authored else arm
                 for arm in row["order"].split(",")]
        headers = fixtures[name]["headers"]
        reps = int(row.get("reps", (1 << 22) // headers)) if full else max(1, 65536 // headers)
        yield {"block": int(row["block"]), "case": name, "layout": layout, "order": order, "reps": reps}


def replay(original, libs, fixtures, calls, cohort, full):
    plan = list(schedule(original, cohort, fixtures, full))
    if full and cohort == "timings":
        # Execute the original final measurement loop, including its validation,
        # random rotation order, eight warmup calls and checked wrapped totals.
        legacy = {(layout, "vive" if role == "rolling" else role): dll for (layout, role), dll in libs.items()}
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()):
            original.measure(Path(temp), legacy)
            actual = table(Path(temp) / "timings.tsv")
        if len(actual) != len(plan):
            raise ValueError("the final scanner schedule length differs from the retained table")
        for row, recorded in zip(plan, actual):
            order = ["rolling" if arm == "vive" else arm for arm in recorded["order"].split(",")]
            if (row["block"], row["case"], row["layout"], row["reps"], row["order"]) != (
                    int(recorded["block"]), recorded["case"], recorded["layout"], int(recorded["reps"]), order):
                raise ValueError("the original final scanner schedule differs from its retained order")
            row["ns"] = {arm: int(recorded[("vive" if arm == "rolling" else arm) + "_ns"]) for arm in order}
            row["checked_sum"] = sum(fixtures[row["case"]]["packet_results"]) * row["reps"] & original.MASK
        return plan
    for row in plan:
        total = sum(fixtures[row["case"]]["packet_results"])
        row["ns"] = {}
        for arm in row["order"]:
            scan = calls[row["case"], row["layout"], arm]
            if scan(8) != total * 8 & original.MASK:
                raise ValueError(f"{cohort}: {arm} warmup mismatch")
            start = perf_counter_ns()
            result = scan(row["reps"])
            row["ns"][arm] = perf_counter_ns() - start
            if result != total * row["reps"] & original.MASK:
                raise ValueError(f"{cohort}: {arm} aggregate mismatch")
            row["checked_sum"] = result
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/core-specialized-scanner")
    parser.add_argument("--output", type=Path, help="write all observations and checked packet results")
    parser.add_argument("--fixtures", type=Path, help="also retain the original 131 timed packet bodies")
    parser.add_argument("--full", action="store_true", help="use the complete original schedule and counts")
    parser.add_argument("--cohort", choices=(*COHORTS, "all"), default="all")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang-18" if shutil.which("clang-18") else "clang")
    parser.add_argument("--cxx", default="clang++-18" if shutil.which("clang++-18") else "clang++")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--rebuild", action="store_true", help="reissue the original scanC and relink all eight products")
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("this recorded ELF placement experiment requires Linux x86-64")
    original, products, build = prepare(args)
    libs, sizes = open_products(original, products)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with redirect_stdout(io.StringIO()) as report:
        original.validate(libs)
    edge_count = int(report.getvalue().split()[0])
    fixtures, calls = frames(original, libs, args.fixtures)
    cohorts = COHORTS if args.cohort == "all" else (args.cohort,)
    rows = {c: replay(original, libs, fixtures, calls, c, args.full) for c in cohorts}
    counts = {c: {"blocks": len(group), "arm_observations": sum(len(row["ns"]) for row in group)}
              for c, group in rows.items()}
    result = {"mode": "original" if args.full else "bounded", "cpu": cpu, "machine": platform.machine(),
              "build": build, "sizes": sizes, "edge_inputs_per_product": edge_count,
              "fixtures": fixtures, "counts": counts, "cohorts": rows}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"mode": result["mode"], "cpu": cpu, "edge_inputs_per_product": edge_count,
                      "timed_packets_per_product": sum(len(v["packet_results"]) for v in fixtures.values()),
                      "linked_products": len(libs), "counts": counts}))


if __name__ == "__main__":
    main()
