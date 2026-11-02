"""Count the original clone into a prepared destination and grade its complete digest."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import build, options


def observe(job, products, directory):
    treatment, case, arm, original = job
    stem = directory / f"{treatment}-{case}-{arm}"
    trace = stem.with_suffix(".callgrind")
    argv = ["valgrind", "--tool=callgrind", "--instr-atstart=no",
            "--callgrind-out-file=" + str(trace), str(products / treatment / arm / "clock-first"),
            *map(str, original["args"]), "1"]
    child = subprocess.run(argv, text=True, capture_output=True, check=True)
    stem.with_suffix(".stdout").write_text(child.stdout)
    stem.with_suffix(".stderr").write_text(child.stderr)
    digest, elapsed = map(int, child.stdout.split())
    if digest != original["digest"] or elapsed <= 0:
        raise ValueError(f"{stem.name} returned {child.stdout!r}")
    instructions = next(int(line.split()[1]) for line in trace.read_text().splitlines() if line.startswith("totals:"))
    return dict(treatment=treatment, case=case, arm=arm, args=original["args"], digest=digest,
                instructions=instructions, original=original[arm], argv=argv)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--full", action="store_true", help="run all 12 prepared destinations in each edition")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--raw", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    args.family = "borrowed"
    products = build(args, instructions=True)
    sources = json.loads((HERE / "original-instructions.json").read_text())
    jobs = [(treatment, case, arm, original)
            for treatment, source in sources.items() for case, original in source["rows"].items()
            if args.full or case in ("word-short", "reuse-short")
            for arm in ("vive", "rust", "cpp")]
    with tempfile.TemporaryDirectory(prefix="vive-prepared-clone-ir-") as scratch:
        directory = args.raw.resolve() if args.raw else Path(scratch)
        directory.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(lambda job: observe(job, products, directory), jobs))
    matched = sum(r["instructions"] == r["original"] for r in results)
    report = dict(full=args.full, children=len(results), matched_instructions=matched, rows=results)
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(results)} complete clone digests and {matched} original instruction counts matched")


if __name__ == "__main__":
    main()
