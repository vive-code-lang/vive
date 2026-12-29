# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare two compiler wheels on the corresponding revisions of the native suite."""
import argparse
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from benchmarks.catalog import ROOT
from benchmarks.comparison import compare, render_comparison


def pair(before, after, baseline, candidate):
    """Share the candidate workload and controls, keeping both Vive exports and runtimes."""
    def cases(manifest):
        return {row["name"]: (row["kernel"], row["shape"], row["unit"], row["units_per_call"])
                for row in manifest["cases"]}

    left, right = cases(baseline), cases(candidate)
    changed = sorted(k for k in left.keys() | right.keys() if left.get(k) != right.get(k))
    if changed:
        raise ValueError(f"Unmatched workloads for {', '.join(changed)}")

    for key in candidate["kernels"]:
        (before / "kernels" / key / "after.c").rename(after / "kernels" / key / "before.c")
    (before / "runtime/after").rename(after / "runtime/before")
    compilers = {
        arm: {**meta["compilers"]["after"], "suite_revision": meta["suite_revision"]}
        for arm, meta in (("before", baseline), ("after", candidate))
    }
    paired = {**candidate, "compilers": compilers,
              "workload_dirty": baseline["workload_dirty"] or candidate["workload_dirty"]}
    (after / "manifest.json").write_text(json.dumps(paired, indent=2) + "\n")


def measure(args, work):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)

    def run(tree, action, stage, receipt, *options):
        dest = work / stage
        result = subprocess.run([tree / "benchmarks/bench", action, *options, "--out", dest], cwd=tree)
        saved = out / (stage + ".json")
        if (dest / receipt).exists():
            shutil.copyfile(dest / receipt, saved)
        if result.returncode:
            for failure in dest.rglob("failures.json"):
                shutil.copyfile(failure, out / (stage + "-failures.json"))
            result.check_returncode()
        return saved

    def prepare(arm, tree, python):
        path = run(tree.resolve(), "prepare", arm, "manifest.json", *args.cases,
                   "--compiler-stdlib", "--after", python.absolute())
        return json.loads(path.read_text())

    baseline = prepare("before", *args.before)
    candidate = prepare("after", *args.after)
    pair(work / "before", work / "after", baseline, candidate)
    # The selected cases are in the manifest. Without an explicit pattern
    # the runner narrows a saved build to its own maintained suite.
    run(ROOT, "check", "verification", "verification.json", "*", "--prepared", work / "after")
    # A second driver loads the exact same candidate library. Its paired
    # ratio measures noise for this workload on this host.
    path = work / "verification/build.json"
    build = json.loads(path.read_text())
    for product in build["products"].values():
        product["arms"]["after_repeat"] = product["arms"]["after"]
    path.write_text(json.dumps(build))
    reports = []
    for seed in args.seed:
        report = run(ROOT, "run", f"seed-{seed}", "results.json", "*", "--built", work / "verification",
                     "--seed", str(seed), "--blocks", str(args.blocks), "--sample-ms", str(args.sample_ms))
        reports.append(json.loads(report.read_text()))
    for table, arm in (("comparison", "before"), ("noise", "after_repeat")):
        with (out / (table + ".tsv")).open("w") as file, redirect_stdout(file):
            render_comparison(reports, compare(reports, arm), None, None)


def worker_code(work, out):
    """Fingerprint the actual inputs and unlinked text, outside the timed blocks."""
    from benchmarks.placement import text_bytes

    products = json.loads((work / "verification/build.json").read_text())["products"]
    workers = {}
    for key, product in products.items():
        workers[key] = {}
        for arm in ("before", "after"):
            source = work / "after/kernels" / key / (arm + ".c")
            with source.open("rb") as file:
                digest = hashlib.file_digest(file, "sha256").hexdigest()
            _, text = text_bytes(Path(product["arms"][arm]["object"]))
            workers[key][arm] = {"source_sha256": digest, "text_bytes": len(text),
                                 "text_sha256": hashlib.sha256(text).hexdigest()}
    (out / "worker-code.json").write_text(json.dumps(workers, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arm in ("before", "after"):
        parser.add_argument("--" + arm, type=Path, nargs=2, required=True, metavar=("TREE", "PYTHON"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--seed", type=int, action="append", help="repeat for more cohorts (default: 101, 202)")
    parser.add_argument("--blocks", type=int, default=15)
    parser.add_argument("--sample-ms", type=float, default=5.0)
    parser.add_argument("--worker-code", action="store_true", help="record C and object text hashes after timing")
    parser.add_argument("--placement", action="append", metavar="CASE",
                        help="replay a selected case at matched offsets after timing (repeatable)")
    parser.add_argument("cases", nargs="*", help="case names or patterns (default: maintained suite)")
    args = parser.parse_args()
    if not args.seed:
        args.seed = [101, 202]
    with TemporaryDirectory(prefix="vive-native-") as temp:
        work = Path(temp)
        measure(args, work)
        if args.worker_code:
            worker_code(work, args.out)
        if args.placement:
            from benchmarks.placement import controlled
            controlled(work, args.out, args.out / "placement", args.seed,
                       ["natural", "0", "48"], selected=set(args.placement))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc))
