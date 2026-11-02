#!/usr/bin/env python3
"""Measure the original marked child reversal, ordered split and swap-loop controls."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.ordered_intervals import prepare
from benchmarks.studies.stdlib.ordered_interval_marks.operators import chunk, vector


def program_key(row):
    return row["program"] + "/" + row["role"]


def build_program(args, row):
    family, provider, role = row["family"], row["provider"], row["role"]
    prepare.build(args, family, provider)
    products = prepare.product_dir(args.cache, family, provider)
    dest = args.cache / "interval-marks" / program_key(row)
    dest.mkdir(parents=True, exist_ok=True)
    exe = dest / "profiled"
    with (dest / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if exe.exists():
            return exe
        flags = ["-O3", "-march=x86-64-v3", "-std=c11"]
        partition = row["study"] == "partition"
        driver = dest / "driver.o"
        subprocess.run([args.cc, *flags, "-c", HERE / "operators" / ("partition.c" if partition else "reverse.c"),
                        "-o", driver], check=True)
        if row["study"] == "width":
            runtime = prepare.compiler(args, row["issuer"], None) / "runtime"
            exchange = chunk.exchange_block if row["control"] == "chunk" else vector.exchange_block
            objects = []
            for member, c_type in (("words", "uint64_t"), ("boxes", "vv_owner")):
                text = (products / "vive" / (member + ".c")).read_text()
                if row["lanes"]:
                    begin = text.index("{ size_t lo = a1, n = a2; for (size_t k = 0; k < n / 2; ++k)")
                    end = text.index(" goto L1;", begin)
                    text = text[:begin] + exchange(c_type, row["lanes"]) + text[end:]
                source = dest / (member + ".c")
                source.write_text(text)
                obj = source.with_suffix(".o")
                subprocess.run([args.cc, *flags, "-I", runtime, "-c", source, "-o", obj], check=True)
                objects.append(obj)
            linker = [args.cc, "-O3"]
        else:
            members = (["map.o", "set.o", "hooks.o"] if partition else
                       {"vive": ["words.o", "boxes.o"], "rust": ["body.a"], "cpp": ["body.o"]}[role])
            objects = [products / role / name for name in members]
            linker = [args.cxx, "-O3", "-march=x86-64-v3"]
        temporary = dest / "linked"
        subprocess.run([*linker, driver, *objects, "-ldl", "-lm", "-pthread", "-o", temporary], check=True)
        temporary.replace(exe)
    return exe


def observe(args, row, program, directory):
    raw = directory / (row["group"] + "-" + program_key(row).replace("/", "-") + "-" + row["case"] + ".callgrind")
    argv = [str(program), *map(str, row["argv"])]
    child = subprocess.run([args.valgrind, "--tool=callgrind", "--instr-atstart=no",
                            "--callgrind-out-file=" + str(raw), *argv],
                           capture_output=True, text=True, check=True)
    digest, marked = map(int, child.stdout.split())
    if digest != row["digest"] or marked != 1:
        raise ValueError((row["case"], row["digest"], child.stdout))
    ir = int(next(line for line in raw.read_text().splitlines() if line.startswith("totals:")).split()[1])
    return {**row, "observed_Ir": ir, "observed_digest": digest}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=["child", "partition", "width"])
    p.add_argument("--full", action="store_true")
    p.add_argument("--cache", type=Path, default=Path(os.getenv("VIVE_ORDERED_INTERVAL_CACHE", "~/.cache/vive-bench/ordered-intervals")).expanduser())
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--retained", type=Path, help="Mapping of original group/program/role names to recovered executable paths")
    p.add_argument("--out", type=Path)
    p.add_argument("--profiles", type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--cc", default=os.getenv("CC", "clang-18"))
    p.add_argument("--cxx", default=os.getenv("CXX", "clang++-18"))
    p.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    p.add_argument("--lake", default="lake")
    p.add_argument("--valgrind", default="valgrind")
    args = p.parse_args()
    with gzip.open(HERE / "original.json.gz", "rt") as stream:
        rows = [row for row in json.load(stream) if row["study"] == args.study]
    if not args.full:
        chosen = {}
        for row in rows:
            chosen.setdefault((row["group"], program_key(row)), row)
        rows = list(chosen.values())
    held = json.loads(args.retained.read_text()) if args.retained else {}
    programs = {}
    for row in rows:
        key = row["group"] + "/" + program_key(row)
        if key not in programs:
            programs[key] = Path(held[key]) if args.retained else build_program(args, row)
    with tempfile.TemporaryDirectory(prefix="vive-ordered-marks-") as tmp:
        directory = args.profiles or Path(tmp)
        directory.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(lambda row: observe(args, row, programs[row["group"] + "/" + program_key(row)], directory), rows))
    report = {"source": "retained executable" if args.retained else "reissued source",
              "study": args.study, "inputs": len(results), "complete_digests": len(results),
              "exact_instruction_counts": sum(r["Ir"] == r["observed_Ir"] for r in results), "rows": results}
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
