#!/usr/bin/env python3
"""Add the emitted public argument checks to the original Clang++ scanner."""
import argparse
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prepared", type=Path, help="portable inputs from benchmarks/bench prepare")
    parser.add_argument("output", type=Path, help="directory for the C++ source and shared library")
    parser.add_argument("--cxx", default="clang++")
    args = parser.parse_args()
    inputs = args.prepared / "kernels/std_byte_trim_end"
    runtime = args.prepared / "runtime/after"
    cpp = (inputs / "baseline.cpp").read_text()
    signature = cpp.index('extern "C" bool cpp_words')
    body = cpp.index("{", signature) + 1
    emitted = (inputs / "after.c").read_text()
    start = emitted.index("  if (!vv_byte_range_valid(result, sizeof *result))")
    end = emitted.index("  vv_bytes x0", start)
    guards = emitted[start:end].replace("result", "used").replace("p0", "data").replace("n0", "size")
    header = (runtime / "vive_core.h").read_text()
    functions = [
        re.search(r"static inline bool " + name + r"\(.*?\n\}", header, re.S).group()
        for name in ("vv_byte_range_valid", "vv_byte_ranges_overlap")
    ]
    args.output.mkdir(parents=True, exist_ok=True)
    source = args.output / "guarded.cpp"
    source.write_text("#include <cstddef>\n#include <cstdint>\n" + "\n".join(functions) +
                      "\n" + cpp[:body] + "\n" + guards + cpp[body:])
    library = args.output / "guarded.so"
    subprocess.run([args.cxx, "-std=c++20", "-O3", "-march=native", "-fPIC", "-shared",
                    "-Dcpp_words=vive_bench_std_byte_trim_end", "-Drestrict=__restrict__",
                    str(source), "-o", str(library)], check=True)
    print(library)


if __name__ == "__main__":
    main()
