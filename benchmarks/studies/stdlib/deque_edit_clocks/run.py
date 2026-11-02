"""Clock indexed deque edits and resident range traversal at their historical boundaries."""
import argparse
from collections import defaultdict
import csv
import gzip
import importlib.util
import json
import os
from statistics import median, quantiles
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import HISTORICAL, INPUTS, KINDS, LAYOUTS, arguments, product, restore, roles
from benchmarks.studies.stdlib.deque_transfer_clock.clock import grade

PREFIX = {"swap": "strategies", "range": "range", "remove": "shift", "slide": "strategies", "helper": "strategies"}
QUICK_MODES = {"swap": (1, 6), "range": (8, 13), "remove": (2, 5), "slide": (2, 13), "helper": (2, 13)}


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def observer(tree, source_label, scope):
    from prepare import PROFILES
    source = PROFILES["sources"][source_label]
    subject = load_module((tree / source["entry"]).parent / "measure.py", "deque_subject")
    if scope == "range":
        digest = lambda kind, size, mode: subject.expected(size, mode)
    else:
        digest = lambda kind, size, mode: subject.model(size, mode)[0]
    sampler = load_module(tree / "core/bench/btree-into/sample_clear.py", "deque_sampler")
    return digest, sampler


def historical_files(scope, out):
    for path in (INPUTS / scope).glob("*.gz"):
        (out / path.stem).write_bytes(gzip.decompress(path.read_bytes()))


def measured_rows(out, name, digest):
    result = grade(out, name, digest)
    records = [json.loads(line) for line in (out / (name + "-samples.jsonl")).read_text().splitlines()]
    children = {row["pid"]: row for row in records}
    cells = defaultdict(list)
    for line in (out / (name + "-groups.jsonl")).read_text().splitlines():
        group = json.loads(line)
        if group["accepted"]:
            rows = [children[pid] for pid in group["pids"]]
            cells[tuple(group["case"])].append({r["arm"]: r["elapsed_ns"] / r["repeats"] for r in rows})
    arms = list(json.loads((out / (name + "-protocol.json")).read_text())["modes"])
    if len(arms) > 2:
        arms[0], arms[1] = arms[1], arms[0]
    with (out / "cell-timings.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "layout", "groups", "left", "right", "left_ns", "right_ns", "q25", "paired_median", "q75"))
        for case, groups in sorted(cells.items()):
            for i, left in enumerate(arms):
                for right in arms[i + 1:]:
                    ratios = [row[left] / row[right] for row in groups]
                    q25, middle, q75 = quantiles(ratios, n=4, method="inclusive")
                    table.writerow((*case, len(groups), left, right, median(row[left] for row in groups),
                                    median(row[right] for row in groups), q25, middle, q75))
    return result


def check_original_table(out, name):
    with (out / "cell-timings.tsv").open() as f:
        actual = {(r["kind"], r["n"], r["mode"], r["layout"], r["left"], r["right"]): r
                  for r in csv.DictReader(f, delimiter="\t")}
    with (out / (name + "-ratios.tsv")).open() as f:
        original = list(csv.DictReader(f, delimiter="\t"))
    for row in original:
        key = (row["kind"], row["n"], row["mode"], row["layout"], row.get("arm", "vive"), row.get("relative_to", "rust"))
        result = actual[key]
        expected = [row.get("arm_ns", row.get("vive_ns")), row.get("other_ns", row.get("rust_ns")),
                    row["q25"], row["median"], row["q75"]]
        observed = [str(round(float(result[k]))) for k in ("left_ns", "right_ns")]
        observed.extend(format(float(result[k]), ".5f") for k in ("q25", "paired_median", "q75"))
        if observed != expected or result["groups"] != row.get("blocks", row.get("pairs")):
            raise ValueError((key, observed, expected))
    if len(actual) != len(original):
        raise ValueError("original and regraded ratio rows differ")
    return {"original_ratio_rows": len(original), "matched_duration_and_quartile_fields": 5 * len(original)}


def execute(args, out):
    name = PREFIX[args.scope]
    plan = json.loads(gzip.decompress((INPUTS / args.scope / (name + "-protocol.json.gz")).read_bytes()))
    original_role = next(iter(HISTORICAL[args.scope].values()))[0]
    oracle_tree = restore(args, original_role)
    digest, sampler = observer(oracle_tree, original_role, args.scope)
    if args.history_only:
        historical_files(args.scope, out)
        measured = measured_rows(out, name, digest)
        return {"scope": args.scope, "source": "original physical children", **measured, **check_original_table(out, name)}
    active = roles(args.scope, args.comparison)
    products = {}
    for role, (source, issuer) in active.items():
        tree, programs = product(args, source, issuer, args.scope)
        if args.sources_only:
            products[role] = {"sources": str(tree), "compiler": str(programs) if programs else None}
            continue
        products[role] = str(programs)
        for kind in (KINDS[args.scope] + "_word", KINDS[args.scope] + "_owner"):
            for layout in LAYOUTS:
                (out / (kind + "-" + role + "-" + layout)).symlink_to(programs / (kind + "-" + layout))
    if args.sources_only:
        return {"scope": args.scope, "comparison": args.comparison, "sources": products}
    cases = [tuple(case) for case in plan["cases"]]
    if args.profile == "quick":
        chosen = {(KINDS[args.scope] + "_" + kind, 4096, mode, layout)
                  for kind, mode, layout in zip(("word", "owner"), QUICK_MODES[args.scope], LAYOUTS)}
        cases = [case for case in cases if case in chosen]
    if args.check_only:
        import subprocess
        kinds = (KINDS[args.scope] + "_word", KINDS[args.scope] + "_owner")
        modes = sorted({case[2] for case in plan["cases"]})
        checked = 0
        for kind in kinds:
            for n in (0, 1, 8, 64):
                for mode in modes:
                    want = digest(kind, n, mode)
                    for arm in active:
                        result = subprocess.check_output([out / (kind + "-" + arm + "-clock-first"), str(n), str(mode), "1"], text=True)
                        value, elapsed = map(int, result.split())
                        if value != want or elapsed <= 0:
                            raise ValueError((arm, kind, n, mode, value, want))
                        checked += 1
        return {"scope": args.scope, "comparison": args.comparison, "complete_child_checks": checked, "products": products}
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    target = args.target_ms or (plan["target_ms"] if args.profile == "original" else 35)
    sampler.measure(out, cpu, cases, digest, target, modes=dict.fromkeys(active, 0), seed=plan["seed"], name=name)
    report = measured_rows(out, name, digest)
    report.update(scope=args.scope, comparison=args.comparison, profile=args.profile, roles=list(active),
                  products=products, cpu=cpu, elapsed_region="prepared deque range" if args.scope == "range" else "complete owner lifecycle")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument("--profile", choices=("quick", "all", "original"), default="quick",
                        help="two representative cells, every bounded cell, or the original 175 ms schedule")
    parser.add_argument("--target-ms", type=int)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--history-only", action="store_true", help="regrade the original child tape and its refused groups")
    parser.add_argument("--check-only", action="store_true", help="compare all source modes on empty and small word/owner inputs")
    parser.add_argument("--artifacts", type=Path, help="new directory for real children, groups, protocol and report")
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    args.repo = args.repo.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-deque-edit-") as tmp:
        out = (args.artifacts or Path(tmp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        result = execute(args, out)
        data = json.dumps(result, indent=2) + "\n"
        (out / "report.json").write_text(data)
        print(data, end="")


if __name__ == "__main__":
    main()
