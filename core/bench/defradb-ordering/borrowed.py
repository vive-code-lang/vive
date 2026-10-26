"""Check and time a two-slice borrowed Core export against the unchanged Rust helper."""

import argparse
import importlib.util
import json
import platform
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ordering_reference", HERE / "check.py")
reference = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reference)
encode, PIN, SOURCE = reference.encode, reference.PIN, reference.SOURCE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-repo", type=Path, required=True)
    parser.add_argument("--corpus", type=Path, required=True)
    parser.add_argument("--library", type=Path)
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--repeats", type=int, default=7)
    parser.add_argument("--iterations", type=int, default=100000)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = subprocess.check_output(["git", "show", f"{PIN}:{SOURCE}"],
                                     cwd=args.rust_repo, text=True)
    start = source.index("pub fn can_be_ordered_by_index(")
    end = source.index("/// Equality-fixed scalar fields", start)
    template = (HERE / "borrowed_harness.rs").read_text()
    harness = template.replace("__RUST_HELPER__", source[start:end])
    with tempfile.TemporaryDirectory(prefix="vive-borrowed-ordering-") as tmp:
        root = Path(tmp)
        program, binary, cases = root / "compare.rs", root / "compare", root / "cases.txt"
        program.write_text(harness)
        count = 0
        with args.corpus.open() as incoming, cases.open("w") as out:
            for line in incoming:
                case = json.loads(line)
                usable, reverse = case["expected"]
                result = 1 + int(reverse) if usable else 0
                out.write(" ".join(map(str, (result, *encode(case["order"], case["index"])))) + "\n")
                count += 1
        started = time.perf_counter_ns()
        flags = ["--edition=2021", "-C", "opt-level=3", "-C", "codegen-units=1"]
        subprocess.run([args.rustc, *flags, str(program), "-o", str(binary)], check=True)
        build_ns = time.perf_counter_ns() - started
        library = str(args.library.resolve()) if args.library else "-"
        with cases.open() as stdin:
            checked = subprocess.run([str(binary), "check", library], stdin=stdin,
                                     capture_output=True, text=True, check=True)
        timings = []
        if args.library:
            measured = subprocess.run([str(binary), "bench", library,
                                       str(args.repeats), str(args.iterations)],
                                      capture_output=True, text=True, check=True)
            timings = [json.loads(line) for line in measured.stdout.splitlines()]
        report = {
            "rust_revision": PIN,
            "rust_function": SOURCE + "::can_be_ordered_by_index",
            "rustc": subprocess.check_output([args.rustc, "--version"], text=True).strip(),
            "rust_build_flags": flags,
            "host": platform.platform(),
            "machine": platform.machine(),
            "rust_reference_build_ns": build_ns,
            "cases": count,
            "checks": checked.stdout.strip(),
            "candidate_library": library,
            "timings": timings,
            "scope": "synthetic helper workloads; prepared decisions, query preparation and full preparation kept separate; actual query-crate integration is separate",
        }
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({k: v for k, v in report.items() if k != "timings"}, indent=2))


if __name__ == "__main__":
    main()
