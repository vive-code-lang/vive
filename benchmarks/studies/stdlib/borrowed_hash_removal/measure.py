"""Count instructions inside two batches of removals from a populated map or set."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from prepare import HERE, ROOT, build

ORIGINAL_ROLES = {"vive": "borrowed", "original": "copied", "cpp": "cpp"}


def sample(work, program, entries, shape, valgrind, destination):
    trace = destination / f"{work}-{entries}-{shape}.callgrind"
    p = subprocess.run([valgrind, "--quiet", "--tool=callgrind", "--collect-atstart=no",
                        "--callgrind-out-file=" + str(trace), program, str(entries), str(shape), "2"],
                       env=os.environ | {"LD_BIND_NOW": "1"}, text=True, capture_output=True, check=True)
    if p.stdout.split() != ["2", "0", "0"]:
        raise ValueError(f"{work} did not return two complete marked batches: {p.stdout!r}")
    value = int(re.findall(r"^totals:\s*(\d+)", trace.read_text(), flags=re.M)[-1])
    return {"role": work, "entries": entries, "shape": shape, "batches": 2, "guest_ir": value,
            "ir_per_batch": value / 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("collection", choices=("map", "set"))
    parser.add_argument("--edition", choices=("historical", "frozen"), default="historical")
    parser.add_argument("--all", action="store_true", help="all twelve retained inputs")
    parser.add_argument("--clock", action="store_true", help="pair the four frozen controls using the marked native timer")
    parser.add_argument("--seed", type=int, default=902941)
    parser.add_argument("--blocks", type=int, default=4)
    parser.add_argument("--target-ms", type=float, default=1.0)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--case", nargs=2, type=int, metavar=("RESIDENTS", "SHAPE"))
    parser.add_argument("--expect-original", action="store_true", help="require the original marked instruction counts")
    parser.add_argument("--history-only", action="store_true")
    parser.add_argument("--original-products", type=Path, help="execute the recovered historical count programs")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_BORROWED_HASH_CACHE", ROOT / ".research-cache/borrowed-hash-removal")))
    parser.add_argument("--issuer-root", type=Path, default=os.environ.get("VIVE_BORROWED_HASH_ISSUERS"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--traces", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    history = json.loads((HERE / "source/historical.json").read_text())[args.collection]
    known = {(r["entries"], r["shape"], ORIGINAL_ROLES[r["role"]]): r["Ir_per_region"] for r in history["rows"]}
    cases = sorted({k[:2] for k in known}) if args.all else [tuple(args.case or (16, 1))]
    if any((n, shape, "borrowed") not in known for n, shape in cases):
        parser.error("choose one of the original inputs in source/historical.json")
    if args.history_only:
        print(json.dumps(history, indent=2))
        return
    if args.edition == "frozen" and (args.expect_original or args.original_products):
        parser.error("the original counts and products belong to --edition historical")
    if args.edition == "historical":
        products = ({role: args.original_products / (key + "-count") for key, role in ORIGINAL_ROLES.items()}
                    if args.original_products else {role: build(args, args.collection, "original", role)
                                                    for role in ORIGINAL_ROLES.values()})
    else:
        products = {edition: build(args, args.collection, edition, "borrowed") for edition in ("before", "after")}
        products.update({role: build(args, args.collection, "controls", role) for role in ("cpp", "rust")})
    if args.clock:
        if args.edition != "frozen":
            parser.error("paired native timing uses --edition frozen")
        from clock import paired
        result = paired(args, cases, products)
    else:
        with tempfile.TemporaryDirectory() as directory:
            target = args.traces or Path(directory)
            target.mkdir(parents=True, exist_ok=True)
            with ThreadPoolExecutor(args.jobs) as workers:
                tasks = [workers.submit(sample, role, program, n, shape, args.valgrind, target)
                         for n, shape in cases for role, program in products.items()]
                rows = [task.result() for task in tasks]
        if args.edition == "historical":
            for row in rows:
                row["recorded_ir_per_batch"] = known[row["entries"], row["shape"], row["role"]]
                if args.expect_original and row["ir_per_batch"] != row["recorded_ir_per_batch"]:
                    raise ValueError(f"historical count differs: {row}")
        result = {"collection": args.collection, "edition": args.edition, "rows": rows}
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
