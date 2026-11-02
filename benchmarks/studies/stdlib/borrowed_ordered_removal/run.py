"""Count guest instructions during borrowed entry and value removal from an ordered map."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import HERE, ROOT, build
from benchmarks.studies.core.optimizer.instructions import guest_instructions


def original(stage):
    with (HERE / "source" / (stage + ".tsv")).open() as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        return {(row["arm"], row["label"]): {key: int(row[key]) for key in
                ("storage", "queries", "mode", "api", "digest", "instructions")} for row in rows}


def measure(job):
    stage, arm, label, case, program, directory = job
    name = "-".join((stage, arm, label))
    profile = directory / (name + ".callgrind")
    argv = ["valgrind", "--tool=callgrind", "--instr-atstart=no", "--callgrind-out-file=" + str(profile),
            str(program), *(str(case[key]) for key in ("storage", "queries", "mode", "api")), "1"]
    child = subprocess.run(argv, capture_output=True, text=True)
    (directory / (name + ".stdout")).write_text(child.stdout)
    (directory / (name + ".stderr")).write_text(child.stderr)
    if child.returncode:
        raise RuntimeError(f"{name} exited {child.returncode}\n{child.stderr}")
    digest, intervals = map(int, child.stdout.split())
    if (digest, intervals) != (case["digest"], 1):
        raise ValueError(f"{name} returned {digest} over {intervals} intervals")
    count = guest_instructions(profile)
    collected = int(re.search(r"Collected\s*:\s*([\d,]+)", child.stderr)[1].replace(",", ""))
    if count != collected:
        raise ValueError(f"{name} disagrees with its Valgrind summary")
    row = {**case, "stage": stage, "arm": arm, "label": label, "instructions": count,
           "profile": str(profile.relative_to(directory.parent))}
    if stage in ("release", "read-first"):
        row["recorded_instructions"] = case["instructions"]
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", action="store_true", help="run all twelve historical shapes")
    parser.add_argument("--case", action="append", help="select an exact historical label")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE",
                        help="use a prepared historical, before or after Core compiler")
    parser.add_argument("--cache", type=Path,
                        default=ROOT / ".research-cache/benchmarks/borrowed-ordered-removal")
    parser.add_argument("--repo", type=Path, default=ROOT, help="Vive Git checkout containing the public source pins")
    parser.add_argument("--artifacts", type=Path, help="retain each child, raw profile and result")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    args = parser.parse_args()
    if sys.platform != "linux" or platform.machine() != "x86_64":
        parser.error("the original x86-64-v3 Callgrind profile requires x86-64 Linux")
    args.cache = args.cache.resolve()
    args.issuers = {role: Path(path).resolve() for role, path in (p.split("=", 1) for p in args.issuer)}
    products = build(args)
    if args.prepare_only:
        print(products / "build.json")
        return
    directory = args.artifacts or Path(tempfile.mkdtemp(prefix="marked-", dir=args.cache))
    raw = directory / "profiles"
    raw.mkdir(parents=True, exist_ok=True)
    tables = {stage: original(stage) for stage in ("release", "read-first")}
    labels = [label for arm, label in tables["release"] if arm == "vive"]
    chosen = args.case or (labels if args.original else ["entry-leaf-hits", "value-full-misses"])
    unknown = set(chosen) - set(labels)
    if unknown:
        parser.error("unknown historical label: " + ", ".join(sorted(unknown)))
    jobs = []
    for stage, table in tables.items():
        for arm in ("vive", "rust", "cpp"):
            program = products / ((stage if arm == "vive" else arm) + "-probe")
            jobs.extend((stage, arm, label, table[arm, label], program, raw) for label in chosen)
    for stage in ("before", "after"):
        jobs.extend((stage, "vive", label, tables["release"]["vive", label],
                     products / (stage + "-probe"), raw) for label in chosen)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(measure, jobs))
    historical = [r for r in rows if "recorded_instructions" in r]
    matches = sum(r["instructions"] == r["recorded_instructions"] for r in historical)
    report = {"study": "stdlib-borrowed-ordered-removal-guest", "labels": chosen,
              "build": json.loads((products / "build.json").read_text()),
              "valgrind": subprocess.check_output(["valgrind", "--version"], text=True).strip(),
              "original_counts": {"equal": matches, "observed": len(historical)}, "observations": rows}
    result = directory / "result.json"
    result.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(rows)} marked batches, {matches}/{len(historical)} historical instruction totals matched")
    print(result)


if __name__ == "__main__":
    main()
