"""Time the full generated traversal against serial Rust and C++ loops on Linux x86-64.

All lengths are below DefraDB's parallel cutoff. The controls visit the same
words directly. Each implementation is called through the same opaque C ABI,
with initialization and complete output verification outside the timed calls.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    rust_flags = ["--edition=2021", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Ccodegen-units=1"]
    cpp_flags = ["-std=c++20", "-O3", "-march=x86-64-v3"]
    with tempfile.TemporaryDirectory(prefix="vive-scoped-cost-") as tmp:
        path = Path(tmp)
        generated = subprocess.check_output(["lake", "env", "lean", "--run", str(HERE / "Emit.lean")],
                                            cwd=CORE, text=True)
        (path / "generated.rs").write_text(generated)
        shutil.copyfile(HERE / "cost.rs", path / "cost.rs")
        subprocess.run(["clang++", *cpp_flags, "-c", str(HERE / "cost.cpp"), "-o", "cpp.o"],
                       cwd=path, check=True)
        subprocess.run(["rustc", *rust_flags, "cost.rs", "-Clink-arg=cpp.o", "-o", "cost"],
                       cwd=path, check=True)
        symbols = ("vive_update", "rust_update", "cpp_update")
        sizes = {}
        for row in subprocess.check_output(["nm", "-S", "cost"], cwd=path, text=True).splitlines():
            fields = row.split()
            if fields[-1] in symbols:
                sizes[fields[-1]] = int(fields[1], 16)
        asm = args.output.with_suffix(".asm")
        asm.write_text("\n".join(subprocess.check_output(
            ["objdump", "-dw", "-Mintel", f"--disassemble={name}", "cost"], cwd=path, text=True)
            for name in symbols))
        lines = subprocess.check_output(["taskset", "-c", str(args.cpu), "./cost"],
                                        cwd=path, text=True).splitlines()
    timings = [dict(words=int(n), trial=int(trial), method=method, calls=int(calls), elapsed_ns=int(ns))
               for n, trial, method, calls, ns in csv.reader(lines)]
    model = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                 if line.startswith("model name"))
    report = dict(cpu=args.cpu, model=model, platform=platform.platform(),
                  rustc=subprocess.check_output(["rustc", "--version"], text=True).strip(),
                  clang=subprocess.check_output(["clang++", "--version"], text=True).splitlines()[0],
                  cpp_flags=cpp_flags, rust_flags=rust_flags, entry_symbol_bytes=sizes, assembly=asm.name,
                  scope="Serial-cutoff indexed u64 slot update. Vive includes dispatch; controls are direct loops.",
                  timings=timings)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    for n in sorted({r["words"] for r in timings}):
        per_call = {m: statistics.median(r["elapsed_ns"] / r["calls"] for r in timings
                                         if r["words"] == n and r["method"] == m)
                    for m in ["vive", "rust-serial", "cpp-serial"]}
        print(n, ", ".join(f"{m} {ns:.2f} ns" for m, ns in per_call.items()))


if __name__ == "__main__":
    main()
