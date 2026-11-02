# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Cross prefix admission and Clang vectorization on the original stereo PCM."""
import argparse
import json
from pathlib import Path
import platform
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.catalog import Case
from benchmarks.measure import host, median_interval, sample


def compile_controls(product, out, cxx):
    inputs = Path(product["inputs"])
    extension = Path(product["arms"]["cpp"]["library"]).suffix
    shared = "-dynamiclib" if platform.system() == "Darwin" else "-shared"
    remarks = ["-Rpass=loop-vectorize", "-Rpass-missed=loop-vectorize", "-Rpass-analysis=loop-vectorize"]
    libraries, diagnostics = {}, {}
    for policy, flags in [("vector", []), ("scalar", ["-fno-vectorize", "-fno-slp-vectorize"])]:
        library = out / ("control-" + policy + extension)
        command = [cxx, "-std=c++20", "-O3", "-fPIC", shared, *flags, *remarks,
                   "-I", str(inputs), str(HERE / "guarded.cpp"), "-o", str(library)]
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stderr)
        libraries[policy] = str(library)
        diagnostics[policy] = [line.split("remark: ", 1)[1] for line in result.stderr.splitlines()
                               if "remark: " in line]
    arms = {"after": product["arms"]["after"], "fitted-vector": product["arms"]["cpp"]}
    for policy in libraries:
        arms["guarded-" + policy] = {"library": libraries[policy], "symbol": "guarded_stereo_peaks"}
    arms["fitted-scalar"] = {"library": libraries["scalar"], "symbol": "cpp_stereo_peaks"}
    return {**product, "arms": arms}, diagnostics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", required=True, type=Path, help="checked native benchmark directory")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--cxx", default="clang++")
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--blocks", type=int, default=15)
    parser.add_argument("--sample-ms", type=float, default=1)
    args = parser.parse_args()
    machine = host(args.cpu)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    built = json.loads((args.built / "build.json").read_text())
    product, diagnostics = compile_controls(built["products"]["stereo_peaks"], out, args.cxx)
    cases = {row["name"]: Case(**row) for row in built["cases"]}
    results = {}
    for width in (16, 32):
        for shape in ("plain", "short"):
            name = f"audio-stereo-peaks-s{width}-{shape}"
            observed = sample(cases[name], product, args.blocks, args.sample_ms, args.seed)
            contrasts = {}
            for numerator, denominator in [("fitted-scalar", "fitted-vector"),
                                            ("guarded-vector", "fitted-vector"),
                                            ("guarded-scalar", "fitted-scalar")]:
                ratios = [row["ns"][numerator] / row["ns"][denominator] for row in observed["samples"]]
                contrasts[numerator + "/" + denominator] = {
                    "median": statistics.median(ratios), "interval95": median_interval(ratios)}
            results[name] = {**observed, "control_ratios": contrasts}
    report = {"host": machine, "seed": args.seed, "blocks": args.blocks, "sample_ms": args.sample_ms,
              "clang_cpp": subprocess.check_output([args.cxx, "--version"], text=True).splitlines()[0],
              "vectorizer_remarks": diagnostics, "results": results}
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    for name, result in results.items():
        print(name, {key: round(value["median"], 3) for key, value in result["control_ratios"].items()})


if __name__ == "__main__":
    main()
