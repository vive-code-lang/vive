#!/usr/bin/env python3
"""Clock original HashSet replacement programs in both physical placements."""
import argparse
from functools import cache
import gzip
import json
import os
from pathlib import Path
from statistics import median, quantiles
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(ROOT / "core/bench/hash-set-replace"), str(ROOT / "core/bench/btree-into")]
from benchmarks.studies.stdlib.deque_transfer_clock.clock import grade, json_lines
from benchmarks.studies.stdlib.hash_set_replace_clocks.products import KINDS, LAYOUTS, prepare_role
from measure import model
from sample_clear import measure

ROLES = {"probe": ("double", "single", "rust"), "spare": ("base", "spare", "rust")}


@cache
def digest(kind, n, mode):
    return model(n, mode)[0]


def ratios(samples, groups, comparisons):
    by_pid = {row["pid"]: row for row in samples}
    cells = {}
    for group in groups:
        if group["accepted"]:
            children = (by_pid[pid] for pid in group["pids"])
            cells.setdefault(tuple(group["case"]), []).append({r["arm"]: r["elapsed_ns"] / r["repeats"] for r in children})
    rows = []
    for (kind, n, mode, layout), blocks in sorted(cells.items()):
        for arm, other in comparisons:
            values = [b[arm] / b[other] for b in blocks]
            quartiles = quantiles(values, n=4, method="inclusive")
            rows.append(dict(kind=kind, n=str(n), mode=str(mode), layout=layout, arm=arm, relative_to=other,
                             blocks=str(len(blocks)), arm_ns=str(round(median(b[arm] for b in blocks))),
                             other_ns=str(round(median(b[other] for b in blocks))),
                             q25=f"{quartiles[0]:.5f}", median=f"{quartiles[1]:.5f}", q75=f"{quartiles[2]:.5f}"))
    return rows


def history(data, comparisons):
    with tempfile.TemporaryDirectory(prefix="vive-set-replace-original-") as tmp:
        out = Path(tmp)
        for key in ("samples", "groups"):
            (out / ("strategies-" + key + ".jsonl")).write_text("".join(json.dumps(row) + "\n" for row in data[key]))
        (out / "strategies-protocol.json").write_text(json.dumps(data["protocol"]))
        result = grade(out, "strategies", digest)
    observed = ratios(data["samples"], data["groups"], comparisons)
    expected = sorted(data["ratios"], key=lambda row: (row["kind"],row["n"],row["mode"],row["layout"],row["arm"],row["relative_to"]))
    observed.sort(key=lambda row: (row["kind"],row["n"],row["mode"],row["layout"],row["arm"],row["relative_to"]))
    if observed != expected:
        raise ValueError("The original balanced child intervals do not reconstruct the published ratios")
    return {**result, "ratio_rows": len(observed), "selection": data["selection"]}


def source_run(args, data, roles, comparisons, out):
    plan = data["protocol"]
    cases = [tuple(case) for case in plan["cases"]]
    if not args.full and not args.all_cells:
        cases = [case for case in cases if (case[0], case[1], case[2]) in (
            ("replace_word", 4096, 3), ("replace_owner", 4096, 1))]
    products = {role: prepare_role(args, role, roles[0] if role == "rust" else roles[1] if role == "cpp" else role)
                for role in roles}
    for role, built in products.items():
        for kind in KINDS:
            for layout in LAYOUTS:
                program = built / (kind + "-" + role + "-" + layout)
                (out / program.name).symlink_to(program)
    checks = []
    for kind, n, mode, layout in cases:
        for role in roles:
            value, _ = map(int, subprocess.check_output([out / (kind + "-" + role + "-" + layout),
                                                        str(n), str(mode), "1"], text=True).split())
            expected = digest(kind, n, mode)
            if value != expected:
                raise ValueError((kind,n,mode,role,value,expected))
            checks.append([kind,n,mode,layout,role,value])
    if args.check_only:
        return {"mode": "source output qualification", "cases": len(cases), "complete_digests": checks}
    orders = plan["orders"] if not args.frozen else None
    if not args.full:
        orders = [roles, roles[::-1]]
    target_ms = plan["target_ms"] if args.full else 64
    measure(out, args.cpu, cases, digest, target_ms,
            modes={arm:0 for arm in roles}, seed=plan["seed"] if args.seed is None else args.seed,
            name="strategies", orders=orders, pilot_ms=45 if args.full else 8)
    sample_rows = json_lines(out / "strategies-samples.jsonl")
    group_rows = json_lines(out / "strategies-groups.jsonl")
    return {**grade(out,"strategies",digest), "complete_digests": checks, "ratios": ratios(sample_rows,group_rows,comparisons)}


def reserve_control(args, out):
    roles = ("checked2n", "checkedn", "rust2n", "rustn")
    rust_version = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    paired = argparse.Namespace(**(vars(args) | {"cache": args.cache / "reserve-control" / rust_version.split()[1]}))
    for arm, language, edition, exact in (
        ("checked2n", "after", "after", False), ("checkedn", "after", "after", True),
        ("rust2n", "rust", "before", False), ("rustn", "rust", "before", True),
    ):
        built = prepare_role(paired if language == "rust" else args, language, edition, input_reserve=exact)
        for layout in LAYOUTS:
            program = built / f"replace_word-{language}-{layout}"
            (out / f"replace_word-{arm}-{layout}").symlink_to(program)
    sizes = (4096, 65536) if args.full or args.all_cells else (4096,)
    cases = [("replace_word", size, 0, layout) for size in sizes for layout in LAYOUTS]
    orders = [roles[i:] + roles[:i] for i in range(len(roles))]
    measure(out, args.cpu, cases, digest, 64, modes={arm: 0 for arm in roles},
            seed=args.seed if args.seed is not None else 349187, name="reserve", orders=orders, pilot_ms=8)
    samples = json_lines(out / "reserve-samples.jsonl")
    groups = json_lines(out / "reserve-groups.jsonl")
    pairs = [("checked2n", "rust2n"), ("checkedn", "rustn"), ("checked2n", "checkedn"), ("rust2n", "rustn")]
    return {**grade(out, "reserve", digest), "rustc": rust_version, "ratios": ratios(samples, groups, pairs)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=ROLES)
    parser.add_argument("--history", action="store_true", help="Regrade the original processes, calibrated intervals and balanced comparisons")
    parser.add_argument("--full", action="store_true", help="Run the full 56-cell source clock at its 175 ms historical calibration")
    parser.add_argument("--all-cells", action="store_true", help="Run every historical input and placement at the short calibration")
    parser.add_argument("--frozen", action="store_true", help="Issue the actual frozen standard libraries and clock them against independent Clang++ and Rust controls")
    parser.add_argument("--reserve-hint-control", action="store_true", help="Compare reserving the input size or twice its size on the frozen word-set build and Rust")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)) if hasattr(os,"sched_getaffinity") else 0)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--cache", type=Path, default=Path(os.getenv("VIVE_HASH_REPLACE_CACHE","~/.cache/vive-bench/hash-set-replace")).expanduser())
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--issuers", type=Path, help="Prepared Core SDK roots keyed by their original Git revision")
    parser.add_argument("--lake", default=os.getenv("LAKE","lake"))
    parser.add_argument("--cc", default=os.getenv("CC","clang-18"))
    parser.add_argument("--cxx", default=os.getenv("CXX","clang++-18"))
    parser.add_argument("--rustc", default=os.getenv("RUSTC","rustc"))
    parser.add_argument("--artifacts", type=Path, help="Fresh directory for physical children, orders and timed products")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with gzip.open(HERE / "original.json.gz","rt") as stream:
        data = json.load(stream)[args.stage]
    previous, selected, rust = ROLES[args.stage]
    comparisons = [(selected, previous), (selected, rust), (previous, rust)]
    if args.history:
        result = history(data, comparisons)
    else:
        roles = ("before","after","cpp","rust") if args.frozen else ROLES[args.stage]
        if args.frozen:
            comparisons = [("after", other) for other in ("before","cpp","rust")]
        with tempfile.TemporaryDirectory(prefix="vive-set-replace-clock-") as temporary:
            out = args.artifacts or Path(temporary)
            out.mkdir(parents=True,exist_ok=True)
            result = reserve_control(args, out) if args.reserve_hint_control else source_run(args,data,roles,comparisons,out)
    result.update(stage=args.stage, source="archived processes" if args.history else "frozen source" if args.frozen or args.reserve_hint_control else "historical source")
    output = json.dumps(result,indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(output)
    else:
        print(output,end="")


if __name__ == "__main__":
    main()
