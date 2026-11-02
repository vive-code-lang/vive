# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare original zip maps and explicit walks under the same historical compiler."""
import argparse
import json
from pathlib import Path
import platform
import runpy
import shutil
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.catalog import Case
from benchmarks.measure import host, median_interval, sample

ISSUERS = {"clamp": "r44-issuer", "threshold": "capture-issuer"}


def prepare_exports(sources, destination, lake):
    from benchmarks.studies.ffmpeg.reservation_products import studies
    from benchmarks.studies.ffmpeg.reservation_products.prepare import issuer_lock, stage
    study = studies()["masked-difference"]
    stage(study, ROOT, sources)
    expand = runpy.run_path(str(HERE / "checked_rows.py"))["write_program"]
    for kind, role in ISSUERS.items():
        tree = study.source(sources, role)
        core = tree / "core"
        compiler = core / ".lake/build/bin/nativeC"
        with issuer_lock(tree):
            if not compiler.is_file():
                with (tree / "nativeC-build.log").open("w") as log:
                    subprocess.run([lake, "build", "nativeC"], cwd=core, stdout=log,
                                   stderr=subprocess.STDOUT, check=True)
        name = kind + "_row"
        original = HERE / "source" / (name + ".vive")
        runtime = study.source(sources, "clamp-width") / "core/runtime" if kind == "clamp" else core / "runtime"
        for form in ("zip", "walk"):
            folder = destination / form / kind
            folder.mkdir(parents=True, exist_ok=True)
            source = original
            if form == "walk":
                source = expand(original, folder)
                source.write_text("import storage\n" + source.read_text())
            with (folder / (name + ".c")).open("w") as generated:
                subprocess.run([compiler, "export", source, name, "vive_" + name],
                               cwd=core, stdout=generated, check=True)
            shutil.copytree(runtime, folder / "runtime", dirs_exist_ok=True)


def add_prefix_control(source, proc, input_count, destination):
    """Clip the destination after the original full-view ABI checks and retain refusal."""
    program = source.read_text()
    signature = f"bool vive_{proc}("
    wrapper = program[program.rindex(signature):].replace(signature, f"bool vive_{proc}_prefix(", 1)
    output = f"  vv_mutbytes x{input_count} = {{ p{input_count}, n{input_count} }};"
    checks, worker = wrapper.split(output)
    call, finish = worker.rsplit("  return true;", 1)
    prefix = [f"  size_t prefix = n{input_count};"]
    for index in range(input_count):
        prefix.append(f"  if (n{index} < prefix) prefix = n{index};")
    prefix.append(f"  if (x{input_count + 1} == 2) prefix -= prefix % 2;")
    prefix.append(f"  vv_mutbytes x{input_count} = {{ p{input_count}, prefix }};")
    destination.write_text(program + "\n" + checks + "\n".join(prefix) + call
                           + f"  return prefix == n{input_count};" + finish)
    return destination


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, help="checked four-arm masked row build")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--sources", type=Path, default=ROOT / ".research-cache/benchmarks/sources")
    parser.add_argument("--prepared", type=Path, help="portable zip/ and walk/ trees emitted by --prepare-only")
    parser.add_argument("--lake")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--blocks", type=int, default=12)
    parser.add_argument("--sample-ms", type=float, default=1)
    parser.add_argument("--case", action="append", help="select a native case by its complete name")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--prefix-controls", action="store_true",
                        help="also time each historical worker on its complete writable pixel prefix")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    inputs = args.prepared or out / "exports"
    if not args.prepared:
        prepare_exports(args.sources, inputs, lake_for(ROOT / "core", args.lake))
    if args.prepare_only:
        print(inputs)
        return
    if args.built is None:
        parser.error("--built is required for timing")
    built = json.loads((args.built / "build.json").read_text())
    machine = host(args.cpu)
    actors = {}
    suffix = ".dylib" if platform.system() == "Darwin" else ".so"
    shared = "-dynamiclib" if suffix == ".dylib" else "-shared"
    for kind in ISSUERS:
        name = "video_masked_" + kind
        if name not in built["products"]:
            continue
        proc = kind + "_row"
        product = built["products"][name]
        arms = dict(product["arms"])
        for form in ("zip", "walk"):
            folder = inputs / form / kind
            lib = out / (proc + "-" + form + suffix)
            source = folder / (proc + ".c")
            if args.prefix_controls:
                source = add_prefix_control(source, proc, 3 if kind == "clamp" else 2,
                                            out / f"{proc}-{form}-prefix.c")
                arms[form + "_prefix"] = {"library": str(lib), "symbol": "vive_" + proc + "_prefix"}
            subprocess.run([args.cc, *built["toolchains"]["c_flags"], shared, "-I", folder / "runtime",
                            source, "-o", lib], check=True)
            arms[form] = {"library": str(lib), "symbol": "vive_" + proc}
        actors[name] = {**product, "arms": arms}
    results = {}
    for row in built["cases"]:
        case = Case(**row)
        if case.kernel not in actors or (args.case and case.name not in args.case):
            continue
        observed = sample(case, actors[case.kernel], args.blocks, args.sample_ms, args.seed)
        ratios = [s["ns"]["walk"] / s["ns"]["zip"] for s in observed["samples"]]
        observed["walk_over_zip"] = {"median": statistics.median(ratios),
                                     "interval95": median_interval(ratios)}
        results[case.name] = observed
    if not results:
        parser.error("no masked row case matched")
    report = dict(host=machine, seed=args.seed, blocks=args.blocks, sample_ms=args.sample_ms,
                  toolchains=built["toolchains"], historical_roles=ISSUERS, results=results)
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    for name, row in results.items():
        print(f"{name}: historical walk / zip {row['walk_over_zip']['median']:.3f}")


if __name__ == "__main__":
    main()
