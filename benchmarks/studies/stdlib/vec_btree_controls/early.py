"""Count the historical read-only predicates or first-duplicate scans on their original sources."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from itertools import groupby, product
import fcntl
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE), str(ROOT / "core/bench/vector-dedup"), str(ROOT / "core/bench/owned-vector")]
import fresh
from prepare import compiler, graph, issue, read
from scoped_ir import read as read_callgrind

MASK = (1 << 64) - 1
FLAGS = ["-O3", "-march=x86-64-v3"]
ENV = os.environ | {"LD_BIND_NOW": "1"}


@cache
def gold(family, kind, case):
    n, shape = case[:2]
    if family == "read-only":
        method = case[2]
        tags = ((i, 0, i // 4, i & 1, i * 256)[shape] for i in range(n))
        kept = [next(items) for _, items in groupby(tags, key=lambda tag: tag & 255 if method else tag)]
        value = 231 + (1 + method) * max(0, n - 1)
    else:
        tags = ((i, i // 8, 0, i & 1)[shape] for i in range(n))
        kept = [tag for tag, _ in groupby(tags)]
        value = len(kept)
    for tag in reversed(kept):
        value = (value * 33 + tag) & MASK
        if family == "first-duplicate" and kind == "owners":
            value = (value * 33 + (tag ^ 90)) & MASK
    return value


def prepare_role(args, family, kind, role, out):
    readonly = family == "read-only"
    name = "read-only" if readonly else "first-" + ("public" if role == "clang" else role)
    root, spec = graph(args.cache, name)
    core = compiler(args.cache, spec["issuer"], args.lake)
    issued = issue(args.cache, name, args.lake)
    symbol = role + "_dedup_work" if readonly else "vive_dedup_" + kind
    region = "xatu_dedup_region" if readonly else "xatu_unique_" + kind
    source = root / "core/bench"
    cpp = source / ("vector-dedup-by/cost.cpp" if readonly else "vector-dedup/controls.cpp")
    link = args.cxx if role == "clang" else args.cc
    cxx_flags = [*FLAGS, "-std=c++20", "-stdlib=libstdc++"]
    c_flags = [*FLAGS, "-std=c11", "-I", core / "runtime"]
    driver = HERE / "source/vec" / ("release-driver.c" if readonly else "structural-driver.c")
    definitions = ["-Dvive_dedup_work=" + symbol] if readonly else ["-DKERNEL=" + symbol]
    subprocess.run([args.cc, *FLAGS, "-std=c11", *definitions, "-c", driver, "-o", out / "driver.o"], check=True)
    for flavor in ("pristine", "outlined"):
        if role == "clang":
            options = cxx_flags.copy()
            unit = cpp
            if readonly:
                options += ["-DOWNED"] if kind == "owner" else []
                options += ["-DMARKERS"] if flavor == "outlined" else []
            else:
                options += ["-Drun_dedup_words=vive_dedup_words", "-Drun_dedup_owners=vive_dedup_owners"]
                if flavor == "outlined":
                    unit = out / "outlined.cpp"
                    unit.write_text(fresh.outline_clang(cpp.read_text()))
        else:
            unit = issued / (kind + ("-pristine.c" if flavor == "pristine" else ".c"))
            options = c_flags
        obj = out / (flavor + ".o")
        subprocess.run([link, *options, "-c", unit, "-o", obj], check=True)
        subprocess.run([link, out / "driver.o", obj, "-o", out / flavor], check=True)
    if readonly and role == "clang":
        extra = ["-DOWNED"] if kind == "owner" else []
        subprocess.run([args.cxx, *cxx_flags, *extra, "-DCHECK_ADDRESSES", cpp, out / "driver.o",
                        "-o", out / "addresses"], check=True)
    return symbol, region


def programs(args, family, original):
    if args.products:
        return {key: {flavor: args.products / path for flavor, path in record.items()}
                for key, record in original["products"].items()}
    base = args.cache / "earlier-products" / family
    base.mkdir(parents=True, exist_ok=True)
    with (base / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for key, spec in original["products"].items():
            kind, role = key.split("/")
            out = base / kind / role
            if not all((out / f).is_file() for f in spec):
                out.mkdir(parents=True, exist_ok=True)
                prepare_role(args, family, kind, role, out)
    return {key: {flavor: base / key / flavor for flavor in spec} for key, spec in original["products"].items()}


def clock_programs(args):
    base = args.cache / "earlier-clock"
    base.mkdir(parents=True, exist_ok=True)
    with (base / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for kind, role in product(("words", "owners"), ("public", "alternate", "clang")):
            out = base / kind / role
            if (out / "clock-first").is_file() and (out / "kernel-first").is_file():
                continue
            out.mkdir(parents=True, exist_ok=True)
            name = "first-" + ("public" if role == "clang" else role)
            root, spec = graph(args.cache, name)
            core = compiler(args.cache, spec["issuer"], args.lake)
            symbol = "vive_dedup_" + kind
            subprocess.run([args.cc, *FLAGS, "-std=c11", "-DKERNEL=" + symbol, "-c",
                            ROOT / "core/bench/vector-dedup/fresh-clock.c", "-o", out / "clock.o"], check=True)
            if role == "clang":
                cc = args.cxx
                source = out / "timed.cpp"
                cpp = root / "core/bench/vector-dedup/controls.cpp"
                source.write_text(fresh.clock_clang(fresh.outline_clang(cpp.read_text()), kind))
                options = ["-std=c++20", "-stdlib=libstdc++", "-Drun_dedup_words=vive_dedup_words",
                           "-Drun_dedup_owners=vive_dedup_owners"]
            else:
                cc = args.cc
                source = out / "timed.c"
                outlined = issue(args.cache, name, args.lake) / (kind + ".c")
                source.write_text(fresh.clock_vive(outlined.read_text(), kind))
                options = ["-std=c11", "-I", core / "runtime"]
            subprocess.run([cc, *FLAGS, *options, "-c", source, "-o", out / "timed.o"], check=True)
            for layout, objects in (("clock-first", ["clock.o", "timed.o"]), ("kernel-first", ["timed.o", "clock.o"])):
                subprocess.run([cc, *(out / o for o in objects), "-pthread", "-ldl", "-lm", "-o", out / layout], check=True)
    return {"/".join([kind, role, layout]): base / kind / role / layout
            for kind, role, layout in product(("words", "owners"), ("public", "alternate", "clang"), ("clock-first", "kernel-first"))}


def measure(row, subjects, family, out):
    kind, role, case = row["kind"], row["role"], tuple(row["case"])
    whole = role + "_dedup_work" if family == "read-only" else "vive_dedup_" + kind
    region = "xatu_dedup_region" if family == "read-only" else "xatu_unique_" + kind
    exe = subjects[kind + "/" + role]["outlined"]
    observed = {}
    for scope, symbol in (("whole", whole), ("region", region)):
        path = out / ("-".join([kind, role, *map(str, case), scope]) + ".cg")
        value = subprocess.check_output(["valgrind", "--quiet", "--tool=callgrind", "--collect-atstart=no",
                                         "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(path),
                                         exe, *map(str, case)], env=ENV, text=True)
        if int(value) != gold(family, kind, case):
            raise ValueError((kind, role, case, "complete survivor digest"))
        _, count, edges = read_callgrind(path, (region,) if scope == "whole" else ())
        observed[scope] = count
        if scope == "whole":
            observed["edge"] = edges[region]
    if observed["region"] != observed["edge"]:
        raise ValueError((kind, role, case, "whole caller edge", observed))
    return dict(row, fresh=observed)


def run(args, original, out):
    subjects = programs(args, args.family, original)
    full_cases = product((0, 1, 2, 9, 31, 4096, 65536), range(5), range(2), (0, 2)) if args.family == "read-only" else product((0, 1, 2, 9, 64, 4096, 65536), range(4))
    cases = list(full_cases)
    tape = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    checks = 0
    for key, files in subjects.items():
        kind = key.split("/")[0]
        expected = [gold(args.family, kind, case) for case in cases]
        for exe in files.values():
            values = list(map(int, subprocess.check_output([exe], input=tape, env=ENV, text=True).split()))
            if values != expected:
                raise ValueError((key, exe, "complete original functional tape"))
            checks += len(values)
    selected = [r for r in original["rows"] if args.full or (r["case"][0] == 4096 and r["case"][1] in (0, 1)
                and (args.family != "read-only" or r["case"][2] == 0))]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(lambda row: measure(row, subjects, args.family, out), selected))
    return {"complete_output_checks": checks, "physical_marks": len(rows), "physical_traces": 2 * len(rows),
            "matching_original_marks": sum(r["region"] == r["fresh"]["region"] for r in rows), "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("read-only", "first-duplicate"))
    parser.add_argument("--archive", action="store_true")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--products", type=Path)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_ADJACENT_APPEND_CACHE", ROOT / ".research-cache/adjacent-append")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    data = json.loads(gzip.decompress((HERE / "results/earlier-originals.json.gz").read_bytes()))[args.family]
    if not all(r["region"] == r["edge"] for r in data["rows"]):
        raise ValueError("original region and independent whole caller edge")
    report = {"family": args.family, "source": data["source"], "original_marks": len(data["rows"]),
              "original_traces": 2 * len(data["rows"])}
    if not args.archive:
        with tempfile.TemporaryDirectory(prefix="vive-dedup-marks-") as tmp:
            directory = args.out or Path(tmp)
            directory.mkdir(parents=True, exist_ok=True)
            report.update(run(args, data, directory))
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "report.json").write_text(json.dumps(report) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "rows"}))


if __name__ == "__main__":
    main()
