"""Compare the original Rust set with the same append over unit and word map values."""
from collections import defaultdict
import os
from pathlib import Path
import random
from statistics import median, quantiles
import subprocess
import tempfile

from benchmarks.studies.stdlib.child_clock import observe
from benchmarks.studies.stdlib.clock_admission import admitted_groups
from prepare import issuer_lock, products, source
from run import FROZEN


def rust_maps(args, spec, original):
    root = args.cache / "set-representation" / spec["subject"]
    with issuer_lock(root):
        if root.is_dir():
            return root
        src = source(args.repo, args.cache, "ordered", spec["subject"], spec["issuer"])
        original_rust = (src / "bench/btree-order/append_cost.rs").read_text()
        rust = os.environ.get("RUSTC") or subprocess.check_output(
            ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip()
        root.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root.parent) as temp:
            stage = Path(temp) / "maps"
            stage.mkdir()
            for role, kind, value in (("unit-map", "()", "()"), ("word-map", "u64", "0u64")):
                build = stage / role
                build.mkdir()
                body = original_rust.replace("BTreeSet::new()", f"BTreeMap::<u64,{kind}>::new()")
                body = body.replace("tree.insert(2*i);", f"tree.insert(2*i,{value});")
                body = body.replace("source.insert(source_key(n,i,shape));",
                                    f"source.insert(source_key(n,i,shape),{value});")
                body = body.replace("for k in tree {", "for (k, _) in tree {")
                body = body.replace("for k in source {", "for (k, _) in source {")
                worker = build / "append_cost.rs"
                worker.write_text(body.replace("use std::collections::{BTreeMap, BTreeSet};",
                                               "use std::collections::BTreeMap;"))
                archive = build / "body.a"
                subprocess.run([rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                                "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3", worker, "-o", archive], check=True)
                for layout in ("clock-first", "clock-padded"):
                    pad = [original / "padding.o"] if layout == "clock-padded" else []
                    subprocess.run([os.environ.get("CXX", "clang++-18"), "-O3", "-march=x86-64-v3",
                                    *pad, original / "driver.o", archive, "-ldl", "-lm", "-pthread",
                                    "-o", build / layout], check=True)
            stage.rename(root)
    return root


def measure(args, data, raw):
    spec, cfg = data["source"], data["config"]
    old = products("ordered", spec, spec["issuer"], args.repo, args.cache, args.issuers)
    checked = products("ordered", spec, FROZEN["after"], args.repo, args.cache, args.issuers)
    controls = rust_maps(args, spec, old)
    paths = {"after": checked / "vive", "rust-set": old / "rust",
             "unit-map": controls / "unit-map", "word-map": controls / "word-map"}
    names = ["set-interleaved", "set-separate"] if args.full else ["set-interleaved"]
    rng = random.Random(args.seed)
    roles = list(paths)
    offers = []
    for name in names:
        index = cfg["labels"].index(name)
        for layout in cfg["layouts"]:
            calls = next(int(r["calls_per_child"]) for r in data["table"]
                         if r["operation"] == name and r["other"] == "rust" and r["layout"] == layout)
            calls = max(1, calls // (args.batch_divisor or (1 if args.full else 16)))
            offset = rng.randrange(len(roles))
            for block in range(8 if args.full else 2):
                pos = (offset + block) % len(roles)
                order = roles[pos:] + roles[:pos]
                if block // len(roles) % 2:
                    order.reverse()
                offers.append((name, index, layout, calls, block, order))
    rng.shuffle(offers)
    def group(job):
        name, index, layout, calls, block, order = job
        children = []
        for role in order:
            child = observe(args, paths[role] / layout, cfg["case_args"][index], calls,
                            data["digests"][str(index)], process=True)
            child["role"] = role
            children.append(child)
        return {"input": name, "layout": layout, "block": block, "children": children}
    groups = admitted_groups(args, offers, group, raw)
    samples = defaultdict(list)
    for g in groups:
        if g["accepted"]:
            samples[g["input"], g["layout"]].append({r["role"]: r["region_ns"] / r["calls"]
                                                       for r in g["children"]})
    pairs = [("unit-map", "rust-set"), ("word-map", "unit-map"), ("after", "rust-set"),
             ("after", "word-map")]
    cells = []
    for (name, layout), blocks in sorted(samples.items()):
        ratios = {a + "/" + b: quantiles([row[a] / row[b] for row in blocks], n=4, method="inclusive")
                  for a, b in pairs}
        cells.append({"input": name, "layout": layout, "blocks": len(blocks), "ratio_quartiles": ratios,
                      "median_ns": {role: median(row[role] for row in blocks) for role in roles}})
    return {"comparison": "set-representation", "seed": args.seed, "accepted": sum(g["accepted"] for g in groups),
            "offered": len(groups), "child_processes": sum(len(g["children"]) for g in groups),
            "cells": cells, "groups": groups}
