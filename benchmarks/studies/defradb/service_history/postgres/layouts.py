#!/usr/bin/env python3
"""Compare short HAVING scans at eight verified ELF function placements."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from components import ORIGINAL, SPLIT_NAMES, splitter_grade

ROLES = ("before", "after")
TARGETS = ("generic", "native")
POSITIONS = range(0, 128, 16)
CASES = ("short/0", "nested-hit/3", "nested-spaces/3")


def prepare(args):
    def product(spec):
        position, role, target = spec
        out = args.cache / str(position) / role / target
        out.mkdir(parents=True, exist_ok=True)
        source = args.products / role
        binding = (source / "binding.rs").read_text().replace(
            "#[no_mangle]", '#[link_section = ".vive_having_body"]\n#[no_mangle]')
        (out / "binding.rs").write_text(binding)
        shutil.copyfile(source / "generated.rs", out / "generated.rs")
        script = out / "placement.ld"
        script.write_text(f"SECTIONS {{ .vive_having ALIGN(128) : {{ . += {position}; "
                          "KEEP(*(.vive_having_body)) } } INSERT BEFORE .text;\n")
        flags = ["-Ctarget-cpu=native"] if target == "native" else []
        with (out / "build.log").open("w") as log:
            subprocess.run([args.rustc, "--edition=2021", "--crate-type=cdylib", "-Copt-level=3",
                            "-Cpanic=abort", *flags, "-C", "link-arg=-Wl,-T," + str(script.resolve()),
                            out / "binding.rs", "-o", out / "impl.so"], stdout=log, stderr=log, check=True)
            subprocess.run([args.cc, "-O3", HERE / "source/splitter_timer.c", "-L", out,
                            "-Wl,-rpath,$ORIGIN", "-l:impl.so", "-o", out / "bench"],
                           stdout=log, stderr=log, check=True)
        symbols = subprocess.check_output(["nm", "-DS", "--defined-only", out / "impl.so"], text=True)
        address, size, _, _ = next(line.split() for line in symbols.splitlines() if line.endswith(" separator"))
        if int(address, 16) % 128 != position:
            raise ValueError(f"{role}/{target} separator at {address}, expected offset {position} modulo 128")
        return {"arm": role, "target": target, "position": position, "symbol_address": address,
                "symbol_bytes": int(size, 16)}

    specs = [(p, r, t) for p in POSITIONS for r in ROLES for t in TARGETS]
    with ThreadPoolExecutor(args.jobs) as pool:
        records = list(pool.map(product, specs))
    receipt = {"products": records, "rustc": subprocess.check_output([args.rustc, "--version"], text=True).strip()}
    (args.cache / "setup.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


def measure(args):
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    setup = json.loads((args.cache / "setup.json").read_text())
    grades = {p: splitter_grade(args.cache / str(p), ROLES, TARGETS, 512) for p in POSITIONS}
    rng, rows = random.Random(args.seed), []
    for block in range(args.rounds):
        cells = [(p, t, c) for p in POSITIONS for t in TARGETS for c in CASES]
        rng.shuffle(cells)
        for position, target, case in cells:
            kind, size = case.split("/")
            arms = list(ROLES)
            rng.shuffle(arms)
            for role in arms:
                bench = args.cache / str(position) / role / target / "bench"
                ns, n, total = map(int, subprocess.check_output(
                    [bench, str(SPLIT_NAMES.index(kind)), size, "2800"], text=True).split())
                if (n, total) != (2800, ORIGINAL["splitter"]["offsets"][case] * 2800):
                    raise ValueError(f"wrong timed offset for {role}/{target}/{position}/{case}")
                rows.append({"arm": role, "target": target, "position": position, "case": case,
                             "block": block, "calls": n, "elapsed_ns": ns})
    summary = {}
    for target in TARGETS:
        for case in CASES:
            ratios = {}
            for p in POSITIONS:
                rates = {role: {x["block"]: x["elapsed_ns"] / x["calls"] for x in rows
                                if (x["arm"], x["target"], x["case"], x["position"]) == (role, target, case, p)}
                         for role in ROLES}
                ratios[p] = statistics.median(v / rates["before"][b] for b, v in rates["after"].items())
            summary[target + "/" + case] = {"paired_post_pre_by_position": ratios,
                                           "median_across_positions": statistics.median(ratios.values())}
    return {"boundary": "original short splitter calls at matched ELF separator addresses modulo 128",
            "cpu": cpu, "seed": args.seed, "setup": setup, "grades": grades, "rows": rows, "summary": summary}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("prepare", "run"))
    p.add_argument("--products", type=Path, default=Path(".research-cache/benchmarks/defradb-services/postgres/splitter"))
    p.add_argument("--cache", type=Path, default=Path(".research-cache/benchmarks/defradb-services/postgres/layouts"))
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--cc", default="clang")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--cpu", type=int)
    p.add_argument("--rounds", type=int, default=3)
    p.add_argument("--seed", type=int, default=6322)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.rounds < 1 or args.jobs < 1:
        p.error("rounds and jobs must be positive")
    report = prepare(args) if args.action == "prepare" else measure(args)
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
