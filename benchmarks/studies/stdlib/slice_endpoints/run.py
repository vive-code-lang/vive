"""Measure a checked shared-slice endpoint on its original prepared owner tapes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import INPUTS, ORIGINAL, ROOT, program, source
from benchmarks.source_patches import source_cache

OPERATIONS = ("first", "last", "is_empty")
SHAPES = ("empty", "single", "alternating", "mixed")
QUICK = (("first", "empty"), ("last", "mixed"), ("is_empty", "alternating"))


def measure(task):
    directory, executable, role, operation, shape, original = task
    stem = f"{role}-{operation}-{shape}"
    raw = directory / (stem + ".callgrind")
    p = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                        f"--callgrind-out-file={raw}", executable, str(OPERATIONS.index(operation)),
                        str(SHAPES.index(shape))], text=True, capture_output=True)
    (directory / (stem + ".stdout")).write_text(p.stdout)
    (directory / (stem + ".stderr")).write_text(p.stderr)
    frame = p.stdout.strip()
    if p.returncode or frame != original["frame"]:
        raise RuntimeError(f"{stem} returned {frame!r}, expected {original['frame']!r}\n{p.stderr}")
    count = int(re.search(r"^totals:\s*(\d+)", raw.read_text(), re.M)[1])
    collected = int(re.search(r"Collected\s*:\s*([\d,]+)", p.stderr)[1].replace(",", ""))
    if count != collected:
        raise ValueError(f"{stem} reported {collected} but recorded {count}")
    record = {"role": role, "operation": operation, "shape": shape, "guest_Ir": count,
              "frame": frame, "profile": "callgrind/" + raw.name}
    if role in ("historical", "rust"):
        record["original_Ir"] = original["vive" if role == "historical" else "rust"]
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_CHECKOUT", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path("/tmp/vive-slice-endpoints"))
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--edition", choices=("historical", "frozen"), default="historical")
    parser.add_argument("--original", action="store_true", help="run all twelve operation/tape combinations")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("the marked x86-64-v3 receiver requires Linux x86-64 and Valgrind")
    args.cache = args.cache.resolve()
    args.cache = source_cache(args.cache, "slice-endpoints",
                              [(args.cache / "sources" / (ORIGINAL + suffix), INPUTS / "endpoints.patch")
                               for suffix in ("", "-unified")])
    args.issuers = {name: Path(path).resolve() for name, path in (s.split("=", 1) for s in args.issuer)}
    selected = source(args.repo, args.cache)
    roles = ("historical", "rust") if args.edition == "historical" else ("before", "after", "cpp", "rust")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        builds = list(pool.map(lambda role: program(args, role, selected), roles))
    if args.prepare_only:
        print(args.cache / "programs")
        return
    archive = json.loads((INPUTS / "original.json").read_text())
    original = {(row["operation"], row["shape"]): row for row in archive["rows"]}
    cases = list(original) if args.original else QUICK
    output = args.artifacts or Path(tempfile.mkdtemp(prefix=args.edition + "-", dir=args.cache))
    raw = output / "callgrind"
    raw.mkdir(parents=True, exist_ok=True)
    tasks = [(raw, args.cache / "programs" / role / "query", role, operation, shape, original[operation, shape])
             for operation, shape in cases for role in roles]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(measure, tasks))
    record = {"study": "stdlib-shared-slice-endpoint-instructions", "edition": args.edition,
              "source": archive["source"], "original_shapes": args.original, "pointer_ranges_checked": 2145,
              "queries_per_mark": 4096, "builds": builds, "observations": rows}
    (output / "result.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{len(rows)} marked endpoint queries passed. Results in {output}")


if __name__ == "__main__":
    main()
