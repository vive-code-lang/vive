"""Measure complete or prepared slice matches with the original Linux process clock."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from model import QUICK, ROOT, STUDIES, answer, grade, histories, regrade
from products import inputs, prepare
from benchmarks.studies.stdlib.source_marks import rust_188


def selected(args, original):
    if args.control:
        original = [case for case in original if case[0].endswith("_word")]
    if args.kind or args.size or args.mode or args.layout:
        return [tuple(case) for case in original if (not args.kind or case[0].endswith("_" + args.kind))
                and (not args.size or case[1] in args.size) and (not args.mode or case[2] in args.mode)
                and (not args.layout or case[3] == args.layout)]
    if args.original or args.events == "build":
        return list(map(tuple, original))
    if args.control:
        return [("query_word", 4096, 3 if args.panel == "edges" else 4, "clock-first"),
                ("query_word", 65536, 11 if args.panel == "edges" else 2, "kernel-first")]
    return QUICK[args.panel]


def counters(args, out, products, roles, cases):
    def run(item):
        (kind, n, mode, layout), role = item
        target = Path(products[role, kind]["directory"])
        exe = target / layout
        symbol = "state_query" if args.panel != "whole" else ("run_" if role in ("cpp", "rust") else "vive_") + kind
        path = out / f"{kind}-{n}-{mode}-{layout}-{role}.callgrind"
        result = subprocess.run(["valgrind", "--quiet", "--tool=callgrind", "--collect-atstart=no",
                                 "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(path),
                                 exe, str(n), str(mode), "1"], text=True, capture_output=True, check=True,
                                env={**os.environ, "LD_BIND_NOW": "1"})
        value = int(result.stdout.split()[0])
        if value != answer(args.panel, n, mode):
            raise ValueError(f"{exe} returned {value} during instruction counting")
        count = int(re.search(r"^summary:\s*(\d+)", path.read_text(), re.MULTILINE)[1])
        if count == 0:
            raise ValueError(f"{symbol} was not entered")
        return dict(kind=kind, n=n, mode=mode, layout=layout, role=role, procedure=symbol,
                    witness=value, guest_Ir=count, profile=path.name)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        return list(pool.map(run, [(case, role) for case in cases for role in roles]))


def elapsed(args, out, products, roles, cases):
    sampler_path = inputs(args) / "regular/core/bench/btree-into/sample_clear.py"
    spec = importlib.util.spec_from_file_location("slice_clock_sampler", sampler_path)
    sampler = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sampler)
    for kind, _, _, layout in cases:
        for role in roles:
            link = out / f"{kind}-{role}-{layout}"
            if not link.exists():
                link.symlink_to(Path(products[role, kind]["directory"]) / layout)
    original = histories()[args.panel]["protocol"]
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    target = args.target_ms if args.target_ms is not None else (original["target_ms"] if args.original else 20)
    sampler.measure(out, cpu, cases, lambda _, n, mode: answer(args.panel, n, mode), target,
                    modes=dict.fromkeys(roles, 0), seed=args.seed if args.seed is not None else original["seed"], name="live")
    protocol = json.loads((out / "live-protocol.json").read_text())
    children = [json.loads(line) for line in (out / "live-samples.jsonl").open()]
    groups = [json.loads(line) for line in (out / "live-groups.jsonl").open()]
    return {"protocol": protocol, **grade(args.panel, protocol, children, groups)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("panel", choices=STUDIES)
    parser.add_argument("--events", choices=("elapsed", "build", "instructions", "regrade"), default="elapsed")
    treatment = parser.add_mutually_exclusive_group()
    treatment.add_argument("--frozen", action="store_true", help="compare frozen Core, Clang++ and Rust on the same original geometry")
    treatment.add_argument("--control", action="store_true", help="compare the checked word equality primitive with the shipping prepared query")
    parser.add_argument("--original", action="store_true", help="select every original case and its 175 ms clock")
    parser.add_argument("--kind", choices=("word", "owner"))
    parser.add_argument("--size", action="append", type=int)
    parser.add_argument("--mode", action="append", type=int)
    parser.add_argument("--layout", choices=("clock-first", "kernel-first"))
    parser.add_argument("--target-ms", type=float)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-slice-match-clock")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_CHECKOUT", ROOT)))
    parser.add_argument("--issuer", type=Path, help="prepared original 75888df90 Core directory")
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)
    parser.add_argument("--lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC"))
    args = parser.parse_args()
    if args.control and (args.panel not in ("query", "edges") or args.kind == "owner"):
        parser.error("--control selects the prepared word prefix or edge query")
    if args.events == "regrade" and (args.frozen or args.control):
        parser.error("--events regrade reads the historical process tape")
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix=f"vive-slice-match-{args.panel}-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    report = {"study": STUDIES[args.panel], "events": args.events, "frozen": args.frozen, "control": args.control}
    if args.events == "regrade":
        report["observations"] = regrade(args.panel)
    else:
        if platform.system() != "Linux" or platform.machine() != "x86_64":
            raise SystemExit("The process clock and its two linked placements require x86-64 Linux.")
        args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
        args.issuers = {"historical": args.issuer, "before": args.before_core, "after": args.after_core}
        protocol = histories()[args.panel]["protocol"]
        roles = list(protocol["modes"])
        if args.frozen:
            roles = ["before", "after", "cpp", "rust"]
        elif args.control:
            roles = ["bulk", "after"]
        if "rust" in roles:
            args.rustc = rust_188(args.rustc)
        cases = selected(args, protocol["cases"])
        if not cases:
            parser.error("no original case matches the requested geometry")
        products = prepare(args, args.panel, roles, sorted({c[0] for c in cases}))
        report["products"] = {f"{role}/{kind}": {k: v for k, v in info.items() if k != "commands"}
                              for (role, kind), info in products.items()}
        if args.events == "elapsed":
            report["observations"] = elapsed(args, out, products, roles, cases)
        elif args.events == "instructions":
            report["instructions"] = counters(args, out, products, roles, cases)
    (out / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    if "observations" in report:
        observed = report["observations"]
        print(f"{report['study']}: {observed['cells']} cells, {observed['accepted_groups']}/{observed['offered_groups']} admitted groups, {observed['children']} checked children")
    else:
        print(f"{report['study']}: {len(report['products'])} checked products, {len(report.get('instructions', []))} marked calls")


if __name__ == "__main__":
    main()
