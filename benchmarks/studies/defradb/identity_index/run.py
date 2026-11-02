#!/usr/bin/env python3
"""Exercise the original DefraDB constructor and production index-selection clients."""
import argparse
import csv
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures"
COHORTS = {
    "packed": ("703", "0839", "6236"),
    "cheap": ("703", "6236", "cc86"),
    "inline": ("6236", "cc86", "bb92"),
}
INDEX_CASES = (
    (1, "equality", "complete"), (5, "equality", "complete"), (5, "compound", "missing"),
    (5, "compound", "complete"), (5, "unmatched", "missing"),
    (16, "compound", "complete"), (64, "compound", "complete"),
)
SHA_CELLS = {
    "default-seed": ("seed", ("uuid-default", "core-8d72", "core-49f2")),
    "default-whole": ("whole", ("uuid-default", "core-8d72", "core-49f2")),
    "evp-seed": ("seed", ("openssl-evp", "core-8d72", "core-49f2")),
    "hardware-seed": ("seed", ("rustcrypto", "uuid-default", "core-49f2")),
    "hardware-whole": ("whole", ("rustcrypto", "uuid-default", "core-49f2")),
    "stack-seed": ("seed", ("openssl-stack", "openssl-evp", "core-49f2")),
}
CID_CELLS = {
    "text-inline": ("text", ("inline-rust", "forwarded", "periodic")),
    "whole-rustcrypto": ("whole", ("matched-rust", "forwarded", "periodic")),
    "text-cpp": ("text", ("cpp", "forwarded", "periodic")),
    "whole-cpp": ("whole", ("cpp", "forwarded", "periodic")),
    "text-callsite": ("text", ("registered", "display", "inline-rust")),
    "whole-callsite": ("whole", ("uuid-default", "display", "inline-rust")),
}
STUDIES = {
    "docid-sha1": "defradb-docid-sha1-providers",
    "cidtext": "defradb-cidtext-constructor",
    "selector-allocations": "defradb-index-selector-allocations",
    "selector-orders": "defradb-index-selector-orders",
}


def invoke(binary, *args):
    return subprocess.check_output([binary, *map(str, args)], text=True)


def scans(products, args, cells):
    rows = []
    for name, (kind, arms) in cells.items():
        for sample in range(args.samples):
            for index in range(len(arms)):
                arm = arms[(index + sample) % len(arms)]
                family = "sha" if cells is SHA_CELLS or arm == "uuid-default" else "cid"
                exe = products / family / arm / ("scan-" + kind)
                actual = json.loads(invoke(exe, FIXTURES / (kind + ".frames"), args.scans, 2))
                if (actual["rows"], actual["bytes"], actual["iterations"], actual["warmups"], actual["result"]) != (
                        59, 3481 if kind == "seed" else 2124, args.scans, 2, str(args.scans)):
                    raise ValueError(f"{name}/{arm}: original client returned unexpected dimensions")
                rows.append({"cell": name, "arm": arm, "sample": sample, "scan": kind,
                             "observed_bytes_per_row": {"seed": 16, "whole": 54, "text": 59}[kind],
                             "cpu_ns_per_59_rows": actual["cpu_ns"] / args.scans,
                             "wall_ns_per_59_rows": actual["wall_ns"] / args.scans,
                             "original_client": actual})
    return {"denominator": "One verified memory-resident scan of 59 original 36-byte CIDs or their 59-byte names.",
            "sample_order": "rotate the three arm positions once per sample", "observations": rows}


def oracle(path):
    with path.open() as stream:
        return [{key: int(value) if key not in ("filter", "estimates") else value
                 for key, value in row.items()} for row in csv.DictReader(stream)]


def counts(products):
    rows = []
    for arm in ("703", "0839", "6236", "6236-porter", "cc86", "bb92", "upstream"):
        exe = products / "selector/alloc" / arm
        if arm in ("upstream", "6236-porter") and not exe.is_file():
            continue
        actual = [{key: int(value) if key not in ("filter", "estimates") else value
                   for key, value in row.items()} for row in csv.DictReader(invoke(exe).splitlines())]
        expected = oracle(FIXTURES / ("selector-0839.csv" if arm == "0839" else "selector-703.csv"))
        fields = ("indexes", "filter", "estimates", "repeats", "ordinal") if arm == "upstream" else tuple(expected[0])
        if [[r[k] for k in fields] for r in actual] != [[r[k] for k in fields] for r in expected]:
            raise ValueError(f"counting-allocator rows disagree with the archived {arm} corpus")
        rows.append({"arm": arm, "inputs": len(actual), "measured_calls": sum(r["repeats"] for r in actual),
                     "totals": {k: sum(r[k] for r in actual) for k in ("allocations", "reallocations", "requested_bytes")},
                     "rows": actual})
    return {"allocator": "The original Rust counting allocator wraps System.",
            "denominator": "40 inputs × 64 selector calls per input. Counters start after input construction and an untimed oracle call.",
            "observations": rows}


def orders(products, args):
    winners = {(r["indexes"], r["filter"], r["estimates"]): r["ordinal"]
               for r in oracle(FIXTURES / "selector-703.csv")}
    rows = []
    for cohort, arms in COHORTS.items():
        for case in INDEX_CASES:
            for sequence, order in enumerate(itertools.permutations(arms)):
                for arm in order:
                    exe = products / "selector/orders" / cohort / arm
                    ordinal, matches, wall, cpu = map(int, invoke(exe, *case, args.calls).split())
                    if (ordinal, matches) != (winners[case], args.calls):
                        raise ValueError(f"{cohort}/{arm}/{case}: selected an unexpected index")
                    rows.append({"cohort": cohort, "case": "/".join(map(str, case)), "order": list(order),
                                 "sequence": sequence, "arm": arm, "ordinal": ordinal, "matches": matches,
                                 "wall_ns": wall, "thread_ns": cpu, "thread_ns_per_call": cpu / matches})
    summary = {}
    for cohort, arms in COHORTS.items():
        summary[cohort] = {}
        for case in INDEX_CASES:
            label = "/".join(map(str, case))
            group = [r for r in rows if r["cohort"] == cohort and r["case"] == label]
            summary[cohort][label] = {arm: statistics.median(r["thread_ns_per_call"] for r in group if r["arm"] == arm)
                                      for arm in arms}
    return {"allocator": "MiMalloc 0.1.52 in the original Rust timing executable",
            "denominator": "One production selector call after one oracle and 32 warmups. Each case uses all six three-arm orders.",
            "calls_per_process": args.calls, "cohorts": COHORTS, "median_thread_ns_per_call": summary, "processes": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=STUDIES)
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--products", type=Path, default=os.environ.get("DEFRA_IDENTITY_INDEX_PRODUCTS"))
    parser.add_argument("--scans", type=int, default=64)
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--calls", type=int, default=4096)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.history:
        print(json.dumps(json.loads((HERE / "history.json").read_text())[args.study], indent=2))
        return
    if args.products is None:
        parser.error("Build the registered products with identity_index/build.py, then set DEFRA_IDENTITY_INDEX_PRODUCTS or --products.")
    products = Path(args.products).resolve()
    sys.path.insert(0, str(HERE))
    from issuers.emit import recovered_work
    products = recovered_work(products.parent) / products.name
    if args.study in ("docid-sha1", "cidtext"):
        data = scans(products, args, SHA_CELLS if args.study == "docid-sha1" else CID_CELLS)
    elif args.study == "selector-allocations":
        data = counts(products)
    else:
        data = orders(products, args)
    result = {"study": STUDIES[args.study], "classification": "fresh bounded native observations",
              "host": platform.platform(), "affinity": sorted(os.sched_getaffinity(0)), "measurement": data}
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
