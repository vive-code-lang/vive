"""Compare mutable map traversal on two link placements and check the original 60-cell clock."""

import argparse
from collections import defaultdict
import fcntl
import json
import os
from pathlib import Path
import random
from statistics import median, quantiles
import subprocess
import sys
import tempfile

from measure import options
from prepare import HERE, issuer, originals, products, run, tree
from benchmarks.studies.stdlib.child_clock import busy

LAYOUTS = ("clock-first", "clock-padded")
BASELINES = ("original", "rust", "cpp")
LABELS = {"word": ["keys-dense-edit", "values-dense-edit", "keys-sparse-edit", "values-sparse-edit"],
          "owner": ["keys-dense-edit", "values-dense-edit", "keys-sparse-edit", "values-sparse-edit",
                    "keys-dense-replace", "values-dense-replace"]}


def regrade():
    corpus = originals()
    saved = {(r["kind"], r["other"], r["operation"], r["layout"]): r for r in corpus["elapsed_table"]}
    checked = []
    for kind, panel in corpus["clocks"].items():
        children = {(c["pid"], c["start_utc_ns"]): c for c in panel["subjects"]}
        rows = defaultdict(list)
        for group in panel["groups"]:
            if not group["accepted"]:
                continue
            other, _, op, layout = group["case"]
            pair = {row["arm"]: row for k in group["processes"] for row in (children[tuple(k)],)}
            a, b = pair["checked"], pair["other"]
            if a["repeats"] != b["repeats"]:
                raise ValueError("unmatched historical call counts")
            rows[other, LABELS[kind][op], layout].append((a["elapsed_ns"] / a["repeats"], b["elapsed_ns"] / b["repeats"]))
        for key, pairs in rows.items():
            original = saved[kind, *key]
            ratios = [a / b for a, b in pairs]
            values = (round(median([a for a, _ in pairs])), round(median([b for _, b in pairs])),
                      *quantiles(ratios, n=4, method="inclusive"))
            expected = (int(original["checked_ns"]), int(original["other_ns"]),
                        *[float(original[field]) for field in ("q25", "paired_median", "q75")])
            if len(pairs) != int(original["pairs"]) or any(abs(a-b)>1e-12 for a,b in zip(values,expected,strict=True)):
                raise ValueError(f"original cell differs for {kind}/{key}: {values} vs {expected}")
            checked.append(original)
    return {"original_children": sum(len(x["subjects"]) for x in corpus["clocks"].values()),
            "admitted_pairs": sum(int(row["pairs"]) for row in checked), "regraded_cells": checked}


def clock_products(args, kind):
    if args.original_products:
        out = args.original_products / f"xatu-map-mut-clock-{kind}-0779"
        return {(role, layout): out / role / layout for role in ("checked", *BASELINES) for layout in LAYOUTS}
    folder = args.cache / "clocks" / args.edition / kind
    folder.parent.mkdir(parents=True, exist_ok=True)
    with (folder.parent / (kind + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (folder / "subjects.json").is_file():
            first_policy, first_edition, chosen_edition = ("first", "historical", "historical") if args.edition == "historical" else ("selected", "before", "after")
            first = products(args, first_policy, first_edition, kind, ["vive", "rust", "cpp"])["vive"].parents[1]
            chosen = products(args, "selected", chosen_edition, kind, ["vive"])["vive"].parents[1]
            src = tree(args, "selected", chosen_edition)
            env = os.environ | {"RUSTC": args.rustc, "VIVE_MAP_FIRST_RUNTIME": str(issuer(args, first_edition) / "runtime")}
            with tempfile.TemporaryDirectory(dir=folder.parent) as staging:
                output = Path(staging) / "products"
                run([sys.executable, HERE / "source/clock-products.py", src, issuer(args, chosen_edition),
                     first, chosen, output, kind], env=env, stdout=subprocess.DEVNULL)
                for name in ("subjects.json", "bindings.json"):
                    file = output / name
                    file.write_text(file.read_text().replace(str(output), str(folder)))
                output.rename(folder)
    return {(role, layout): folder / role / layout for role in ("checked", *BASELINES) for layout in LAYOUTS}


def observe(path, residents, mode, calls, sibling):
    ticks = busy(sibling)
    p = subprocess.Popen([path, str(residents), str(mode), str(calls)],
                         env=os.environ | {"LD_BIND_NOW": "1"}, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stdout, err = p.communicate()
    if p.returncode:
        raise RuntimeError(f"{path}: {p.returncode}: {err}")
    digest, elapsed = map(int, stdout.split())
    policy = 2 if mode >= 4 else 1
    if digest != (((residents * 33 + residents) * 33 + policy) * calls) & ((1 << 64)-1):
        raise ValueError(f"wrong final-map digest for {path}, n={residents}, mode={mode}")
    return {"pid": p.pid, "calls": calls, "digest": digest, "elapsed_ns": elapsed,
            "sibling_ticks": busy(sibling) - ticks if sibling is not None else 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=("historical", "frozen"), default="historical")
    parser.add_argument("--all", action="store_true", help="all sixty original input, comparator and placement cells")
    parser.add_argument("--history-only", action="store_true")
    parser.add_argument("--original-products", type=Path)
    parser.add_argument("--blocks", type=int, default=2)
    parser.add_argument("--original-calls", action="store_true", help="use the original calibrated calls per child")
    parser.add_argument("--calls", type=int, default=1, help="fresh checked maps per bounded native child")
    parser.add_argument("--seed", type=int, default=902941)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--out", type=Path)
    options(parser)
    args = parser.parse_args()
    if args.original_products and args.edition != "historical":
        parser.error("the original products belong to the historical edition")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.history_only:
        result = regrade()
    else:
        result = execute(args)
    text = json.dumps(result, indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")


def execute(args):
    reference = regrade()
    selected = [r for r in reference["regraded_cells"] if args.all or
                (r["kind"], r["operation"], r["other"], r["layout"]) == ("word", "keys-dense-edit", "rust", "clock-first")]
    actors = {kind: clock_products(args, kind) for kind in {row["kind"] for row in selected}}
    rng = random.Random(args.seed)
    plan = [(row, block) for row in selected for block in range(args.blocks)]
    rng.shuffle(plan)
    groups, ratios = [], defaultdict(list)
    for row, block in plan:
        kind, other, layout, label = (row[k] for k in ("kind", "other", "layout", "operation"))
        mode, n = LABELS[kind].index(label), int(row["n"])
        calls = int(row["calls_per_child"]) if args.original_calls else args.calls
        order = (other, "checked") if block % 2 else ("checked", other)
        for attempt in range(24):
            children = {role: observe(actors[kind][role, layout], n, mode, calls, args.sibling) for role in order}
            accepted = all(child["sibling_ticks"] == 0 for child in children.values())
            groups.append({"kind":kind,"operation":label,"other":other,"layout":layout,"block":block,
                           "attempt":attempt,"order":order,"accepted":accepted,"children":children})
            if accepted:
                ratios[kind,label,other,layout].append(children["checked"]["elapsed_ns"]/children[other]["elapsed_ns"])
                break
        else:
            raise RuntimeError(f"sibling stayed busy for {kind}/{label}/{other}/{layout}")
    return {"edition":args.edition,"seed":args.seed,"blocks":args.blocks,"cpu":args.cpu,"sibling":args.sibling,
            "roles":("selected/first/Rust/Clang++" if args.edition=="historical" else "after/before/Rust/Clang++"),
            "groups":groups,"checked_over_control":{"/".join(key):median(values) for key,values in ratios.items()}}


if __name__ == "__main__":
    main()
