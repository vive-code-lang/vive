"""Compare a callable Core ordering port with the pinned, unchanged Rust helper."""

import argparse
import json
import platform
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
SOURCE = "crates/query/src/planner/index_selection/conditions.rs"


def encode(order, index):
    symbols = {}

    def intern(name):
        if name not in symbols:
            symbols[name] = len(symbols)
        return symbols[name]

    words = [len(order), len(index)]
    for path, descending in order:
        ids = [intern(name) for name in path]
        words.extend((len(path), ids[0] if ids else 0, int(descending)))
    for name, descending in index:
        words.extend((intern(name), int(descending)))
    return words


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-repo", type=Path, required=True)
    parser.add_argument("--corpus", type=Path, required=True,
                        help="JSONL from the independent ordering-oracle/check.py --cases")
    parser.add_argument("--library", type=Path,
                        help="Shared library exporting bool vive_ordering(const uint64_t*, size_t, uint64_t*)")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--iterations", type=int, default=100000)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = subprocess.check_output(
        ["git", "show", f"{PIN}:{SOURCE}"], cwd=args.rust_repo, text=True)
    start = source.index("pub fn can_be_ordered_by_index(")
    end = source.index("/// Equality-fixed scalar fields", start)
    harness = (HERE / "harness.rs").read_text().replace("__RUST_HELPER__", source[start:end])
    count = 0
    with tempfile.TemporaryDirectory(prefix="vive-ordering-") as tmp:
        root = Path(tmp)
        program = root / "compare.rs"
        binary = root / "compare"
        cases = root / "cases.txt"
        program.write_text(harness)
        with args.corpus.open() as incoming, cases.open("w") as out:
            for line in incoming:
                case = json.loads(line)
                usable, reverse = case["expected"]
                result = 1 + int(reverse) if usable else 0
                words = encode(case["order"], case["index"])
                out.write(" ".join(map(str, (result, *words))) + "\n")
                count += 1
        started = time.perf_counter_ns()
        subprocess.run([args.rustc, "--edition=2021", "-C", "opt-level=3",
                        "-C", "codegen-units=1", str(program), "-o", str(binary)], check=True)
        reference_build_ns = time.perf_counter_ns() - started
        library = str(args.library.resolve()) if args.library else "-"
        started = time.perf_counter_ns()
        with cases.open() as stdin:
            run = subprocess.run([str(binary), "check", library], stdin=stdin,
                                 text=True, capture_output=True, check=True)
        conformance_ns = time.perf_counter_ns() - started
        timings = []
        if args.library:
            run_bench = subprocess.run(
                [str(binary), "bench", library, str(args.repeats), str(args.iterations)],
                text=True, capture_output=True, check=True)
            timings = [json.loads(line) for line in run_bench.stdout.splitlines()]
        report = {
            "rust_revision": PIN,
            "rust_function": SOURCE + "::can_be_ordered_by_index",
            "rustc": subprocess.check_output([args.rustc, "--version"], text=True).strip(),
            "host": platform.platform(),
            "machine": platform.machine(),
            "rust_reference_build_ns": reference_build_ns,
            "conformance_ns": conformance_ns,
            "cases": count,
            "checks": run.stdout.strip(),
            "candidate_library": library,
            "timings": timings,
            "scope": ("extracted upstream helper and callable Core function" if args.library else
                      "Rust reference and packed-input controls only; Core not executed") +
                     "; full planner/DB execution is separate",
        }
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({k: v for k, v in report.items() if k != "timings"}, indent=2))


if __name__ == "__main__":
    main()
