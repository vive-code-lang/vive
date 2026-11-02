"""Count the original Vec dedup and BTree append instruction regions."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE), str(ROOT / "core/bench/btree-order"), str(ROOT / "core/bench/owned-vector")]
from append_perf import digest as tree_digest
from scoped_ir import read as read_callgrind
from prepare import graph, issue

tree_digest = cache(tree_digest)
SOURCE = HERE / "source"
SPECS = json.loads((SOURCE / "guest-products.json").read_text())
ORIGINAL = json.loads(gzip.decompress((HERE / "results/guest-originals.json.gz").read_bytes()))
VEC = ("release", "keyed", "mutable")
FLAGS = ["-O3", "-march=x86-64-v3"]
RUST_FLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
ENV = os.environ | {"LD_BIND_NOW": "1"}


@cache
def vec_digest(n, shape):
    """Independent original projected_cost.py model used by all three callers."""
    kept = []
    for i in range(n):
        later = (i, 0, i // 4, i & 1)[shape]
        if kept:
            later += 256
            kept[-1] += 256
            if later & 255 == kept[-1] & 255:
                continue
        kept.append(later)
    h = 231 + 2 * max(0, n - 1)
    for value in reversed(kept):
        h = (33 * h + value) % (1 << 64)
    return h


def locate(path):
    return ROOT / path[5:] if path.startswith("repo:") else SOURCE / path


def build_program(work, key, program, cc, cxx, rust, cache_root, lake):
    family = program["cohort"]
    output = work / key
    output.parent.mkdir(parents=True, exist_ok=True)
    out = output.parent
    vec = family in VEC
    spec = SPECS[family if vec else "tree"]
    kind = program["kind"]
    language = program["source_type"]
    driver = out / "driver.o"
    subprocess.run([cc, *FLAGS, "-c", locate(spec["driver"]), "-o", driver], check=True)
    if language == "Rust":
        archive = out / "rust.a"
        cfg = ["--cfg", "owned"] if vec and kind == "owner" else []
        if vec:
            cfg += ["--cfg", "markers"]
        subprocess.run([rust, *RUST_FLAGS, *cfg, locate(spec["rust" if vec else "rs"]), "-o", archive], check=True)
        objects, linker = [driver, archive], cc
    elif language == "C++":
        obj = out / "control.o"
        subprocess.run([cxx, *FLAGS, "-std=c++20", "-stdlib=libstdc++", "-c", locate(spec["cpp"]), "-o", obj], check=True)
        objects, linker = [driver, obj], cxx
    else:
        role = "threaded" if family == "threaded" else output.parent.name
        name = family if vec else "tree-" + role
        issued = issue(cache_root, name, lake)
        runtime = graph(cache_root, name)[0] / "core/runtime"
        units = [issued / (kind + ".c")] if vec else [issued / "map.c", issued / "set.c"]
        objects = []
        for unit in units:
            obj = out / (Path(unit).stem + ".o")
            subprocess.run([cc, *FLAGS, "-std=c11", "-I", runtime, "-c", unit, "-o", obj], check=True)
            objects.append(obj)
        objects = [driver, *objects] if vec else [*objects, driver]
        linker = cc
    libraries = ["-ldl", "-lm", "-pthread"] if vec or language in ("Rust", "C++") else []
    subprocess.run([linker, *objects, *libraries, "-o", output], check=True)
    return output


def selection(profile, full):
    cohorts = {"release": ("release",), "keyed": ("keyed",), "mutable": ("mutable",),
               "vec-whole": VEC, "append": ("queue", "threaded"), "all": (*VEC, "queue", "threaded")}[profile]
    cases = []
    for r in ORIGINAL["cases"]:
        if r["cohort"] not in cohorts:
            continue
        if profile != "all" and r["region"] != ("whole" if profile == "vec-whole" else "operation"):
            continue
        if not full:
            keep = r["n"] == 4096 and r["shape"] in (0, 2) if r["cohort"] in VEC else (r["n"], r["m"], r["shape"]) in ((17, 13, 0), (65, 67, 1))
            if not keep:
                continue
        cases.append(r)
    return cases


def count(case, exe, destination):
    gold = vec_digest(case["n"], case["shape"]) if case["cohort"] in VEC else tree_digest(*map(int, case["argv"]))
    def invoke(command):
        value = int(subprocess.check_output([*command, exe, *case["argv"]], text=True, env=ENV))
        if value != gold or value != case["digest"]:
            raise ValueError((case["program"], case["argv"], gold, value))
    invoke([])
    cmd = ["valgrind", "--quiet", "--tool=callgrind", "--collect-atstart=no", "--callgrind-out-file=" + str(destination)]
    if case["marker"]:
        cmd.append("--toggle-collect=" + case["marker"])
    invoke(cmd)
    callees = ("xatu_dedup_region",) if case["region"] == "whole" else ()
    _, instructions, edges = read_callgrind(destination, callees)
    return {**case, "fresh_ir": instructions, **({"operation_edge_ir": edges[callees[0]]} if callees else {})}


def grade_tables(cohorts):
    values = {(r["cohort"], r["kind"], r["n"], r["m"], r["shape"], r["role"]): r["original_ir"]
              for r in ORIGINAL["cases"] if r["region"] == "operation"}
    graded = 0
    for cohort in cohorts:
        for row in ORIGINAL["paired_tables"][cohort]:
            for field, instructions in row.items():
                if not field.endswith("_Ir"):
                    continue
                role = field[:-3]
                source = "queue" if cohort == "threaded" and role != "threaded" else cohort
                key = source, row["kind"], int(row["n"]), int(row.get("m", 0)), int(row["shape"]), role
                if values[key] != int(instructions):
                    raise ValueError((key, "original paired table differs from the Callgrind profile"))
                graded += 1
    return graded


def check_outputs(programs, cases):
    checked = 0
    for key, exe in programs.items():
        rows = [r for r in cases if r["program"] == key]
        if rows[0]["cohort"] in VEC:
            modes = sorted({int(r["argv"][2]) for r in rows})
            inputs = [(n, shape, mode, spare) for n in (0, 1, 2, 9, 31, 4096, 65536)
                      for shape in range(4) for mode in modes for spare in (0, 2)]
            data = "".join(" ".join(map(str, row)) + "\n" for row in inputs)
            output = subprocess.check_output([exe], input=data, text=True, env=ENV)
            if list(map(int, output.split())) != [vec_digest(n, s) for n, s, _, _ in inputs]:
                raise ValueError((key, "word sequence or owning payload changed"))
            checked += len(inputs)
        else:
            for row in rows:
                value = int(subprocess.check_output([exe, *row["argv"]], text=True, env=ENV))
                if value != tree_digest(*map(int, row["argv"])):
                    raise ValueError((key, row["argv"], "ordered map/set contents changed"))
                checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=("release", "keyed", "mutable", "vec-whole", "append", "all"))
    parser.add_argument("--full", action="store_true", help="run every original size and shape")
    parser.add_argument("--archive", action="store_true", help="show the retained original counters")
    parser.add_argument("--products", type=Path, help="use original extracted source-host program directories")
    parser.add_argument("--built", type=Path, help="reuse source-built programs previously retained by --out")
    parser.add_argument("--out", type=Path, help="retain the fresh programs and Callgrind outputs")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_ADJACENT_APPEND_CACHE", ROOT / ".research-cache/adjacent-append")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    args = parser.parse_args()
    cases = selection(args.profile, args.full or args.archive)
    cohorts = sorted({r["cohort"] for r in cases})
    tables = {k: ORIGINAL["paired_tables"][k] for k in cohorts}
    report = {"profile": args.profile, "source_cohorts": cohorts, "paired_table_rows": {k: len(v) for k, v in tables.items()},
              "original_counters": len(cases), "original_table_instruction_fields": grade_tables(cohorts)}
    if args.archive:
        report["cases"] = cases
    else:
        with tempfile.TemporaryDirectory(prefix="vive-collection-counters-") as temporary:
            work = (args.out or Path(temporary)).resolve()
            work.mkdir(parents=True, exist_ok=True)
            programs = {}
            for key in sorted({r["program"] for r in cases}):
                original = ORIGINAL["programs"][key]
                if args.products:
                    programs[key] = args.products / original["packet"] / original["product"]
                elif args.built:
                    programs[key] = args.built / "programs" / key
                else:
                    programs[key] = build_program(work / "programs", key, original, args.cc, args.cxx, args.rustc, args.cache.resolve(), args.lake)
            report["qualified_complete_outputs"] = check_outputs(programs, cases)
            dumps = work / "callgrind"
            dumps.mkdir(exist_ok=True)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                jobs = [pool.submit(count, r, programs[r["program"]], dumps / f"{i}.cg") for i, r in enumerate(cases)]
                results = [job.result() for job in jobs]
            keys = ("cohort", "kind", "n", "m", "shape", "role")
            isolated = {tuple(r[k] for k in keys): r["fresh_ir"] for r in results if r["region"] == "operation"}
            for r in results:
                key = tuple(r[k] for k in keys)
                if "operation_edge_ir" in r and key in isolated and r["operation_edge_ir"] != isolated[key]:
                    raise ValueError((key, "whole-export edge differs from the isolated operation"))
            report.update(cases=results, matching_original=sum(r["fresh_ir"] == r["original_ir"] for r in results),
                          counter_regions=dict(Counter(r["region"] for r in results)),
                          products="retained" if args.products else "source-built")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
