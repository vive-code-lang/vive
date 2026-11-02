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


def compile_controls(product, libraries, cxx):
    inputs = Path(product["inputs"])
    shared = "-dynamiclib" if platform.system() == "Darwin" else "-shared"
    remarks = ["-Rpass=loop-vectorize", "-Rpass-missed=loop-vectorize", "-Rpass-analysis=loop-vectorize"]
    diagnostics = {}
    for policy, flags in [("vector", []), ("scalar", ["-fno-vectorize", "-fno-slp-vectorize"])]:
        command = [cxx, "-std=c++20", "-O3", "-fPIC", shared, *flags, *remarks,
                   "-I", str(inputs), str(HERE / "guarded.cpp"), "-o", libraries[policy]]
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stderr)
        diagnostics[policy] = [line.split("remark: ", 1)[1] for line in result.stderr.splitlines()
                               if "remark: " in line]
    return {"clang_cpp": subprocess.check_output([cxx, "--version"], text=True).splitlines()[0],
            "vectorizer_remarks": diagnostics}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", required=True, type=Path, help="checked native benchmark directory")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--controls", type=Path, help="reuse the two compiled controls and Clang remarks from a prior --out")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--cxx", default="clang++")
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--full", action="store_true", help="use the original 15 paired blocks on all four inputs")
    parser.add_argument("--blocks", type=int, help="override the default of one paired block, or 15 with --full")
    parser.add_argument("--sample-ms", type=float, default=1)
    args = parser.parse_args()
    blocks = args.blocks if args.blocks is not None else (15 if args.full else 1)
    machine = host(args.cpu)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    built = json.loads((args.built / "build.json").read_text())
    base = built["products"]["stereo_peaks"]
    controls = args.controls.resolve() if args.controls else out
    suffix = Path(base["arms"]["cpp"]["library"]).suffix
    libraries = {policy: str(controls / ("control-" + policy + suffix)) for policy in ("vector", "scalar")}
    manifest = controls / "controls.json"
    if args.controls:
        compiler = json.loads(manifest.read_text())
    else:
        compiler = compile_controls(base, libraries, args.cxx)
        manifest.write_text(json.dumps(compiler, indent=2) + "\n")
    arms = {"after": base["arms"]["after"], "fitted-vector": base["arms"]["cpp"]}
    for policy, library in libraries.items():
        arms["guarded-" + policy] = {"library": library, "symbol": "guarded_stereo_peaks"}
    arms["fitted-scalar"] = {"library": libraries["scalar"], "symbol": "cpp_stereo_peaks"}
    product = {**base, "arms": arms}
    cases = {row["name"]: Case(**row) for row in built["cases"]}
    results = {}
    for width in (16, 32):
        for shape in ("plain", "short"):
            name = f"audio-stereo-peaks-s{width}-{shape}"
            observed = sample(cases[name], product, blocks, args.sample_ms, args.seed)
            contrasts = {}
            for numerator, denominator in [("fitted-scalar", "fitted-vector"),
                                            ("guarded-vector", "fitted-vector"),
                                            ("guarded-scalar", "fitted-scalar")]:
                ratios = [row["ns"][numerator] / row["ns"][denominator] for row in observed["samples"]]
                contrasts[numerator + "/" + denominator] = {
                    "median": statistics.median(ratios), "interval95": median_interval(ratios)}
            results[name] = {**observed, "control_ratios": contrasts}
    report = {"host": machine, "seed": args.seed, "blocks": blocks, "sample_ms": args.sample_ms,
              **compiler, "results": results}
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    for name, result in results.items():
        print(name, {key: round(value["median"], 3) for key, value in result["control_ratios"].items()})


if __name__ == "__main__":
    main()
