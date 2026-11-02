"""Count the whole mutable hash-map call or just its checked key/value editing worker."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile

from prepare import FROZEN, ROOT, module, originals, products, resident_control


read_mark = module(ROOT / "core/bench/owned-vector/scoped_ir.py").read


def options(parser):
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_MAP_MUT_CACHE", ROOT / ".research-cache/map-mut")))
    parser.add_argument("--issuer-root", type=Path, default=os.environ.get("VIVE_MAP_MUT_ISSUERS"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--lake", default="lake")


def mark(spec, program, valgrind, folder):
    old_pid, kind, role, n, method, op, sparse, region, expected, digest = spec["row"]
    worker = "vive_edited" if region == "whole" else ("edit_keys", "edit_values")[method]
    filename = f"{spec['edition']}-{spec['policy']}-{kind}-{role}-{n}-{method}-{op}-{sparse}-{region}.callgrind"
    trace = folder / filename
    result = subprocess.run([valgrind, "--quiet", "--tool=callgrind", "--collect-atstart=no",
                             "--toggle-collect=" + worker, "--callgrind-out-file=" + str(trace),
                             program, *map(str, (n, method, op, sparse))],
                            env=os.environ | {"LD_BIND_NOW": "1"}, check=True, text=True, capture_output=True)
    if int(result.stdout) != digest:
        raise ValueError(f"{filename} returned {result.stdout} instead of {digest}")
    callee = ("edit_keys", "edit_values")[method]
    pid, ir, edges = read_mark(trace, [callee] if region == "whole" else [])
    return {k: v for k, v in zip(("policy", "edition", "kind", "role", "residents", "method", "operation", "sparse",
                                  "region", "original_pid", "digest", "guest_ir", "recorded_ir", "measured_pid", "worker_ir"),
                                 (spec["policy"], spec["edition"], kind, role, n, method, op, sparse, region,
                                  old_pid, digest, ir, expected, pid, edges.get(callee, ir)), strict=True)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("instructions", "scans", "resident"))
    parser.add_argument("--policy", choices=originals()["instructions"])
    parser.add_argument("--scan-region", choices=("mutation", "whole", "both"), default="mutation",
                        help="measure the edited iterator, the enclosing call, or both in the six scan trials")
    parser.add_argument("--edition", choices=("historical", "frozen"), default="historical")
    parser.add_argument("--all", action="store_true", help="all original marked input/role pairs")
    parser.add_argument("--expect-original", action="store_true")
    parser.add_argument("--history-only", action="store_true")
    parser.add_argument("--original-products", type=Path)
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--traces", type=Path)
    parser.add_argument("--out", type=Path)
    options(parser)
    args = parser.parse_args()
    archive = originals()
    policies = ["selected"] if args.study == "instructions" else ["first", "find", "groups", "direct-find", "ascending", "density"]
    if args.policy:
        policies = [args.policy]
    if args.study == "resident":
        policies = ["resident-control"]
    if args.edition == "frozen" and (args.expect_original or args.original_products or args.study != "instructions"):
        parser.error("source-policy and resident-slot controls use their original issuer")
    shapes = {(r["kind"], int(r["n"]), ("iter_mut", "values_mut").index(r["method"]),
               ("inspect", "edit", "replace", "first16").index(r["operation"]), int(r["sparse"]))
              for r in archive["scan_table"]}
    work = []
    for policy in policies:
        rows = archive["resident_controls"]["marks"] if args.study == "resident" else archive["instructions"][policy]["marks"]
        for row in rows:
            _, kind, role, n, method, op, sparse, region, _, _ = row
            shape = (kind, n, method, op, sparse)
            if args.study == "scans" and (shape not in shapes or role != "vive" or
                                          args.scan_region not in ("both", region)):
                continue
            representative = ("word", 4096 if args.study == "instructions" else 65536, 0, 1, 1)
            if not args.all and shape != representative:
                continue
            editions = (list(FROZEN) if role == "vive" else ["historical"]) if args.edition == "frozen" else ["historical"]
            for edition in editions:
                work.append({"row": row, "policy": policy, "edition": edition})
    if args.history_only:
        print(json.dumps(work, indent=2))
        return
    actors = {}
    for item in work:
        _, kind, role, *_ = item["row"]
        key = (item["policy"], item["edition"], kind, role)
        if key not in actors:
            actors[key] = (resident_control(args, kind, role) if args.study == "resident"
                           else products(args, *key[:3], [role])[role])
    with tempfile.TemporaryDirectory() as temporary:
        folder = args.traces or Path(temporary)
        folder.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            jobs = [pool.submit(mark, item, actors[item["policy"], item["edition"], *item["row"][1:3]],
                                args.valgrind, folder) for item in work]
            rows = [job.result() for job in jobs]
    changed = [r for r in rows if r["guest_ir"] != r["recorded_ir"]]
    if args.expect_original and changed:
        raise ValueError(f"{len(changed)} original marked counts differ; first {changed[0]}")
    result = {"study": args.study, "edition": args.edition, "observations": rows, "changed_count": len(changed)}
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
