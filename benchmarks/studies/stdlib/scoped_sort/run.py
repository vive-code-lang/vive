#!/usr/bin/env python3
"""Measure the real selected mutable child using the two historical link layouts."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import time
import json

from build import HERE, ROOT, CFLAGS, products, load
from clocks import measure
from model import expected, regrade
from owners import replay as owner_replay


def arguments():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--study", choices=("initial", "orientation", "owners"), default="initial")
    p.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    p.add_argument("--cohorts", nargs="+", choices=("historical", "shipping", "recovered"), default=["historical", "shipping"])
    p.add_argument("--archived-products", type=Path)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/scoped-sort")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--output", "--out", type=Path)
    p.add_argument("--blocks", type=int)
    p.add_argument("--batch-divisor", type=int)
    p.add_argument("--seed", type=int, default=676932)
    p.add_argument("--cpu", type=int)
    p.add_argument("--sibling", type=int)
    p.add_argument("--skip-counters", action="store_true")
    p.add_argument("--reference", action="store_true", help="Run the original 128 Lean reference cases for the owner study")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default="lake")
    for role in ("historical", "before", "after"): p.add_argument("--" + role + "-core", type=Path)
    return p.parse_args()


def check(program, case, direction):
    ok, digest, wire = expected(*case, direction)
    result = subprocess.run([program, *map(str, case)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode or result.stderr.split() != [str(int(ok)).encode(), str(digest).encode()] or result.stdout != wire:
        raise RuntimeError(("Complete drain or refusal changed", program, case, result.returncode, result.stderr[-250:], len(result.stdout), len(wire)))
    return {"case": case, "ok": ok, "words": len(wire) // 8, "digest": digest}


def counter(args, exe, case, digest, role, direction, label):
    folder = exe.parent
    counter = folder / "counter"
    if not counter.is_file():
        driver = folder / "counter.o"
        subprocess.run([args.cc, "-std=c11", *CFLAGS, "-c", HERE / "counter_host.c", "-o", driver], check=True)
        body = folder / ("words_" + direction + ".a" if role == "rust" else "stock.o" if role == "cpp" else "body.o")
        subprocess.run([args.cxx if role == "cpp" else args.cc, *CFLAGS, driver, body,
                        "-lm", "-ldl", "-pthread", "-o", counter], check=True)
    profile = folder / ("callgrind." + label)
    output = subprocess.check_output(["valgrind", "--tool=callgrind", "--collect-atstart=no", "--cache-sim=no",
                                      "--branch-sim=no", "--trace-children=no", "--callgrind-out-file=" + str(profile),
                                      "--log-file=" + str(profile.with_suffix(".log")), counter, *map(str, case)], text=True)
    if output.split() != ["1", str(digest)]: raise RuntimeError((role, label, output))
    ir = int(next(l.split()[1] for l in profile.read_text().splitlines() if l.startswith("summary: ")))
    if not ir: raise RuntimeError(("Empty marked sort", role, label))
    return ir


def collect(args):
    began = time.monotonic()
    args.cache = args.cache.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    if args.cpu is not None: os.sched_setaffinity(0, {args.cpu})
    rust = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    if not rust.startswith("rustc 1.88.0") and shutil.which("rustup"):
        args.rustc = subprocess.check_output(["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip()
        rust = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    if not rust.startswith("rustc 1.88.0"): raise ValueError("This receiver needs the original Rust 1.88.0 control")
    if args.study == "owners": return owner_replay(args)
    original = load("original-observations.json.gz")[args.study]
    recorded = regrade(original)
    labels = original["config"]["labels"]
    cases = list(range(len(labels))) if args.profile == "original" else [i for i, label in enumerate(labels) if "4k" in label]
    args.blocks = args.blocks if args.blocks is not None else (8 if args.profile == "original" else 2)
    args.batch_divisor = args.batch_divisor or (1 if args.profile == "original" else 4)
    batches = {(r["case"][2], r["case"][3]): r["repeats"] for r in original["subjects"] if r["phase"] == "full"}
    suffixes = original["config"].get("case_subject_suffixes", ["/ascending"] * len(labels))
    roles_by_cohort = {"historical": ("historical", "rust"), "shipping": ("before", "after", "cpp", "rust"),
                       "recovered": ("historical", "rust")}
    roles = sorted({role for cohort in args.cohorts for role in roles_by_cohort[cohort]})
    programs, checks, counts, bindings = {}, [], [], {}
    for i in cases:
        case = original["config"]["case_args"][i]
        direction = suffixes[i].lstrip("/")
        _, digest, _ = expected(*case, direction)
        if digest != int(original["digests"][str(i)]): raise RuntimeError(("Archived result differs from full model", labels[i]))
        programs[i] = {layout: {} for layout in original["config"]["layouts"]}
        for role in roles:
            made = products(args, args.study, role, direction)
            capture = products(args, args.study, role, direction, capture=True)["capture"]
            checks.append(dict(arm=role, direction=direction, label=labels[i], **check(capture, case, direction)))
            for extra in [(0, 0, 0, 3), (17, 8, 0, 2), (17, 18, 1, 3)]:
                if not any(r["arm"] == role and r["direction"] == direction and tuple(r["case"]) == extra for r in checks):
                    checks.append(dict(arm=role, direction=direction, label="edge", **check(capture, extra, direction)))
            for layout, exe in made.items():
                programs[i][layout][role] = exe
                tag = "/".join([role, direction, layout])
                if tag not in bindings:
                    symbol = next(l for l in subprocess.check_output(["nm", "-n", exe], text=True).splitlines() if l.endswith(" T vive_sort_case"))
                    bindings[tag] = {"entry_address": int(symbol.split()[0], 16), "executable_bytes": exe.stat().st_size}
            if not args.skip_counters:
                counts.append({"arm": role, "direction": direction, "label": labels[i],
                               "Ir": counter(args, made["clock-first"], case, digest, role, direction, labels[i])})
    series = []
    for cohort in args.cohorts:
        selected = {i: {layout: {role: programs[i][layout][role] for role in roles_by_cohort[cohort]}
                        for layout in original["config"]["layouts"]} for i in cases}
        if cohort == "recovered":
            if args.archived_products is None: raise ValueError("Supply the recovered products directory for this cohort")
            for i in cases:
                for layout, arms in selected[i].items():
                    for role in arms:
                        path = args.archived_products / ("vive" if role == "historical" else role) / layout
                        arms[role] = path / suffixes[i].lstrip("/") if args.study == "orientation" else path
        series.append(measure(args, original, cases, selected, batches, cohort))
    return {"study": args.study, "profile": args.profile, "source": original["source"], "rust": rust,
            "original_regrade": recorded, "cpu": args.cpu, "sibling": args.sibling, "seed": args.seed,
            "blocks": args.blocks, "batch_divisor": args.batch_divisor, "bindings": bindings,
            "checks": checks, "counters": counts, "series": series, "study_seconds": time.monotonic() - began}


if __name__ == "__main__":
    args = arguments()
    result = collect(args)
    text = json.dumps(result, separators=(",", ":")) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    else:
        print(text, end="")
