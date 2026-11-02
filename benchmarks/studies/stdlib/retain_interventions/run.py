"""Replay original prepared ordered-retain profiles and isolated worker changes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))

from benchmarks.studies.stdlib.retain_interventions import measure, products
from benchmarks.studies.stdlib.stable_retain import prepare


def selections(args):
    if args.mode == "profile":
        quick_count = 65536 if args.clock else 16
        counts = args.count or ([16, 4096, 65536] if args.full else [quick_count])
        arms = ("before", "after", "cpp", "rust") if args.clock else ("resident", "original", "cpp", "rust", "before", "after")
        for arm in args.arm or arms:
            source = "original" if arm == "original" else "resident"
            role = "historical" if arm in ("original", "resident") else arm
            for count in counts:
                yield source, role, arm, str(count), measure.Shape(count, 255, 0, True)
    else:
        groups = args.grid or (products.GRIDS if args.full else ("storage-before",))
        shapes = args.case or (list(measure.SHAPES) if args.full else ("set-short",))
        for grid in groups:
            for arm in args.arm or ("historical", "cpp", "rust", "before", "after"):
                for name in shapes:
                    yield grid, arm, arm, name, measure.SHAPES[name]


def run(args, artifacts):
    started = time.perf_counter_ns()
    jobs = []
    changed = None
    if args.mode == "workers":
        changed, actors = products.interventions(args, args.worker, args.full)
        full_counts = (16, 4096, 65536) if args.directions else (65536,)
        counts = args.count or (full_counts if args.full else (4096,))
        shapes = {str(count): measure.Shape(count, 255, 0, True) for count in counts}
        if args.case or (args.check_only and args.directions and args.full):
            shapes = {name: measure.SHAPES[name] for name in args.case or measure.SHAPES}
        for name, (exe, workers) in actors.items():
            for shape_name, shape in shapes.items():
                jobs.append((exe, shape, {"selection": "storage-worker", "arm": name,
                                          "case": shape_name, "changed_workers": workers}))
    else:
        requests = list(selections(args))
        pairs = list(dict.fromkeys((source, role) for source, role, *_ in requests))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            binaries = dict(zip(pairs, pool.map(lambda pair: products.product(args, *pair)[1], pairs)))
        for source, role, arm, name, shape in requests:
            jobs.append((binaries[(source, role)], shape, {"selection": source, "arm": arm, "case": name}))

    if args.clock:
        from benchmarks.studies.stdlib.retain_interventions.clock import compare
        groups, paired = compare(args, jobs)
        return {"study": "keep-profile-clock", "source": products.graphs()["roles"]["resident"],
                "selected_issuers": {"before": prepare.BEFORE, "after": prepare.AFTER},
                "seed": args.seed, "cpu": args.cpu, "sibling": args.sibling, "calls": args.calls,
                "blocks": args.blocks, "whole_replay_ns": time.perf_counter_ns() - started,
                "observations": groups, "paired": paired}

    def execute(job):
        exe, shape, metadata = job
        raw = artifacts / metadata["selection"] / metadata["arm"] / (metadata["case"] + ".callgrind")
        if args.prepare_only:
            return metadata
        profile = args.mode == "profile"
        sites = profile and (args.sites or (args.full and shape.count == 65536))
        return metadata | measure.observe(exe, shape, raw, profile=profile, check_only=args.check_only, sites=sites)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(execute, jobs))
    return {"study": args.mode, "sources": products.graphs()["roles"],
            "selected_issuers": {"before": prepare.BEFORE, "after": prepare.AFTER},
            "prepare_only": args.prepare_only, "check_only": args.check_only, "changed_workers": changed,
            "whole_replay_ns": time.perf_counter_ns() - started, "observations": rows}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=("profile", "grid", "workers"))
    ap.add_argument("--repo", type=Path, default=ROOT)
    ap.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/ordered-retain")
    ap.add_argument("--issuer", action="append", default=[], metavar="REVISION=CORE",
                    help="use a prebuilt original nativeC and matching runtime")
    ap.add_argument("--before-core", type=Path)
    ap.add_argument("--core", type=Path, help="post-unification Core directory")
    ap.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    ap.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    ap.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    ap.add_argument("--lake", default="lake")
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--check-only", action="store_true", help="run each real client and check its full digest")
    ap.add_argument("--prepare-only", action="store_true", help="build the selected native clients")
    ap.add_argument("--arm", action="append", help="select a historical, before, after, Rust or C++ arm")
    ap.add_argument("--grid", action="append", choices=products.GRIDS)
    ap.add_argument("--case", action="append", choices=measure.SHAPES)
    ap.add_argument("--count", type=int, choices=(16, 4096, 65536), action="append")
    ap.add_argument("--worker", action="append", help="base, all, vv_p_N or omit-vv_p_N")
    ap.add_argument("--directions", action="store_true", help="isolate direct input and output projection of vv_p_25")
    ap.add_argument("--sites", action="store_true", help="also report the set_work instruction sites")
    ap.add_argument("--clock", action="store_true", help="pair the native prepared set clocks of the two issuers and controls")
    ap.add_argument("--blocks", type=int, default=4)
    ap.add_argument("--calls", type=int, default=5)
    ap.add_argument("--seed", type=int, default=902941)
    ap.add_argument("--cpu", type=int)
    ap.add_argument("--sibling", type=int)
    ap.add_argument("--min-cpu-wall", type=float, default=0.8)
    ap.add_argument("--jobs", type=int, default=1, help="concurrent independent builds or guest counter processes")
    ap.add_argument("--artifacts", type=Path, help="retain per-arm raw Callgrind profiles")
    ap.add_argument("--report", type=Path)
    args = ap.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    args.counter_profiles = False
    args.issuers = {pin: Path(path).resolve() for pin, path in (item.split("=", 1) for item in args.issuer)}
    for pin, root in ((prepare.BEFORE, args.before_core), (prepare.AFTER, args.core)):
        if root:
            args.issuers[pin] = root.resolve()
    if args.clock and (args.mode != "profile" or args.prepare_only or args.check_only):
        ap.error("--clock selects a measured keep-profile run")
    if args.clock and args.arm and ("after" not in args.arm or len(set(args.arm)) < 2):
        ap.error("--clock needs the after arm and at least one comparison arm")
    if args.mode == "profile":
        allowed = {"resident", "original", "cpp", "rust", "before", "after"}
    else:
        allowed = {"historical", "cpp", "rust", "before", "after"}
    if args.arm and set(args.arm) - allowed:
        ap.error(f"arms for {args.mode}: {', '.join(sorted(allowed))}")
    with tempfile.TemporaryDirectory(prefix="vive-ordered-retain-") as temp:
        result = run(args, args.artifacts or Path(temp))
    data = json.dumps(result, indent=2) + "\n"
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(data)
        print(f"{args.mode}: {len(result['observations'])} observations")
    else:
        sys.stdout.write(data)


if __name__ == "__main__":
    main()
