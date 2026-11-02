"""Replay the registered endian field exports and the two separate compiler cohorts."""
import argparse
from functools import lru_cache
import gzip
import json
import os
from pathlib import Path

import prepare
from oracle import expected_digest
from benchmarks.studies.core.compiler_clock import measure

DIGEST = lru_cache(None)(expected_digest)
MODES = ("full", "truncated", "bad", "mixed")
ARMS = ("parent", "candidate", "rust", "cpp")
QUICK_MEDIA = {("png_file_header", "full", 0), ("wav_stream_start", "mixed", 16),
               ("md5_init", "truncated", 32)}
QUICK_ORDERS = {ARMS[i:] + ARMS[:i] for i in range(4)}


def tape(name):
    return json.load(gzip.open(prepare.HERE / (name + ".json.gz"), "rt"))


def media_jobs(data, complete):
    timed = data["timings"]
    warm_count = len(data["children"]) - len(timed)
    for row in data["children"][:warm_count]:
        exe, mode, calls = row["argv"]
        arm, name, offset = Path(exe).name.split("-")
        cell = name, MODES[int(mode)], int(offset)
        if complete or cell in QUICK_MEDIA:
            yield -1, arm, cell, int(calls), row
    for i in range(0, len(timed), 4):
        group = timed[i:i + 4]
        row = group[0]
        trial = int(row["trial"])
        cell = row["export"], row["shape"], int(row["address_mod64"])
        order = tuple(r["arm"] for r in group)
        if not complete and (cell not in QUICK_MEDIA or trial >= 24 or order not in QUICK_ORDERS):
            continue
        for position, r in enumerate(group):
            child = data["children"][warm_count + i + position]
            elapsed, digest = map(int, child["stdout"].split())
            if (r["arm"] != order[position] or int(r["position"]) != position or
                    elapsed != int(r["elapsed_ns"]) or digest != int(r["digest"])):
                raise ValueError(("original timed child", child["pid"]))
            yield trial, r["arm"], cell, int(r["calls"]), child


def media(args):
    product = None if args.history else prepare.media(args)
    result = {}
    for cc, _ in prepare.COMPILERS:
        data = tape("media-" + cc)
        rows = []
        warm = timed = 0
        for trial, arm, (name, shape, pad), calls, original in media_jobs(data, args.original or args.history):
            mode = MODES.index(shape)
            expected = DIGEST(name, mode, calls)
            if (original["exit"] or original["stderr"] or original["mask"] != [68] or
                    int(original["stdout"].split()[1]) != expected):
                raise ValueError(("original media output", original["pid"]))
            if trial == -1:
                warm += 1
            else:
                timed += 1
            if product is not None:
                exe = product / "per-site" / cc / f"{arm}-{name}-{pad}"
                observed = measure([exe, mode, calls], cpu=args.cpu, capture=True)
                if observed["exit"] or observed["stderr"] or observed["cpus"] != [args.cpu]:
                    raise ValueError(("media process", observed))
                elapsed, digest = map(int, observed["stdout"].split())
                if digest != expected:
                    raise ValueError(("media output", cc, arm, name, shape, pad, digest, expected))
                rows.append({"trial": trial, "arm": arm, "export": name, "shape": shape, "pad": pad,
                             "calls": calls, "elapsed_ns": elapsed, "digest": digest, "child": observed})
        result[cc] = {"warmups": warm, "timed_children": timed, "original_layout": data["layout"]}
        if args.history:
            result[cc]["original_cells"] = data["cells"]
        if product is not None:
            result[cc]["observations"] = rows
    return result


def compiler(args):
    history = tape("compiler-" + args.panel)
    if not args.history:
        inputs = prepare.source(args)
        cores = {"parent": prepare.issuer(args, "parent"), "candidate": prepare.issuer(args, "final")}
        units = prepare.compiler_units(args, cores, inputs)
        runtimes = {arm: core / "runtime" for arm, core in cores.items()}
        if args.panel == "compact":
            runtimes["candidate"] = prepare.compact_runtime(args, cores["candidate"])
    rows = []
    warm = timed = 0
    for old in history["children"]:
        kind, case, arm, trial = (old[key] for key in ("kind", "case", "arm", "trial"))
        if not args.original and not args.history and (trial > 1 or case not in ("png_header", "mixed_fields")):
            continue
        if (old["exit"] or old["stderr"] or old["mask"] != [68] or
                old["wall_ns"] != old["mono"][1] - old["mono"][0]):
            raise ValueError(("original compiler child", old["pid"]))
        if trial == -1:
            warm += 1
        else:
            timed += 1
        if args.history:
            continue
        if kind == "emit":
            path, proc = prepare.CASES[case]
            argv = [cores[arm] / ".lake/build/bin/nativeC", "export", inputs / path, proc, "vive_measure"]
        else:
            argv = [kind, "-std=c11", "-O3", "-march=x86-64-v3", "-ffunction-sections", "-I", runtimes[arm],
                    "-c", units / f"{case}-{arm}.c", "-o", "/dev/null"]
        child = measure(argv, cpu=args.cpu)
        if child["exit"] or child["stderr"] or child["cpus"] != [args.cpu]:
            raise ValueError(("compiler process", child))
        rows.append({"kind": kind, "case": case, "arm": arm, "trial": trial, "position": old["position"],
                     "child": child})
    result = {"warmups": warm, "timed_children": timed, "original_cells": history["cells"]}
    if not args.history:
        result["observations"] = rows
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("panel", choices=("media", "compact", "final"))
    p.add_argument("--original", action="store_true", help="run the original balanced placement or compile schedule")
    p.add_argument("--history", action="store_true", help="regrade the original child records and timings")
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--cpu", type=int)
    p.add_argument("--out", type=Path)
    prepare.arguments(p)
    args = p.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    args.issuer_cache = (args.issuer_cache or args.cache).resolve()
    if not args.history:
        args.cache.mkdir(parents=True, exist_ok=True)
        args.cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    result = {"panel": args.panel, "profile": "history" if args.history else "original" if args.original else "bounded"}
    if args.prepare_only:
        if args.panel == "media":
            result["products"] = str(prepare.media(args))
        else:
            cores = {arm: prepare.issuer(args, role) for arm, role in (("parent", "parent"), ("candidate", "final"))}
            result["products"] = str(prepare.compiler_units(args, cores, prepare.source(args)))
            if args.panel == "compact":
                result["runtime"] = str(prepare.compact_runtime(args, cores["candidate"]))
    else:
        result["results"] = media(args) if args.panel == "media" else compiler(args)
    output = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
