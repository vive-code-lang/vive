"""Build the historical text subjects, region markers and independent controls."""
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.text_program import build_issuer, compile_program, rust_path_flags, source_snapshot
from benchmarks.toolchain_sources import issuer_lock, retained_product_cache

with gzip.open(HERE / "profiles.json.gz", "rt") as stream:
    DATA = json.load(stream)

# These clients compile the control as a Rust static library and call both providers from C.
STANDALONE = {
    "ascii-query": ("utf8-ascii/cost.vive", "ascii_work", "utf8-ascii/cost.rs", "utf8-ascii/driver.c"),
    "ascii-case": ("utf8-ascii/mutate_cost.vive", "ascii_mut_work", "utf8-ascii/mutate_cost.rs",
                   "utf8-ascii/mutate_driver.c"),
    "utf16": ("utf16/cost.vive", "utf16_work", "utf16/cost.rs", None),
    "capacity": ("utf8-mutate/capacity_cost.vive", "storage_work", "utf8-mutate/capacity_cost.rs",
                 "utf8-mutate/capacity_cost_driver.c"),
}
SOURCE_PATHS = ["core/std", "core/bench/utf8-mutate", "core/bench/utf8-ascii",
                "core/bench/utf16", "core/bench/utf8-owned-bytes"]


def source(args, pin):
    return source_snapshot(args.repo, args.cache / "text-inputs", pin, DATA["sources"][pin], SOURCE_PATHS, HERE)


def compiler(args, pin):
    recipe = DATA["issuers"].get(pin, {})
    patch = HERE / "issuers" / recipe["patch"] if recipe.get("patch") else None
    return build_issuer(args.repo, args.cache, pin, args.lake, base=recipe.get("base"), patch=patch)


def export(core, source, entry, symbol, destination, *, marked=False):
    cmd = [core / ".lake/build/bin/nativeC", "export", source, entry, symbol]
    if marked:
        cmd.extend(["--trust-foreign-module", source])
    with destination.open("w") as unit:
        subprocess.run(cmd, stdout=unit, check=True)


def relocate(text, subject, target):
    return re.sub(r"^import \.\./\.\./std/(\S+\.vive)$",
                  lambda match: "import " + os.path.relpath(subject / "std" / match[1], target),
                  text, flags=re.MULTILINE)


def c_path_flags(source, stage):
    original = stage.get("c_source_path")
    return ["-ffile-prefix-map=" + str(source) + "=" + original] if original else []


def standalone(args, stage, core, subject, harness, target):
    root, entry, rust, driver = STANDALONE[stage["kind"]]
    bench = harness / "bench"
    observed = target / "workload.vive"
    observed.write_text(relocate((bench / root).read_text(), subject, target))
    unit = target / "native.c"
    export(core, observed, entry, stage["symbol"], unit)
    text = unit.read_text()
    for worker, name in stage["bindings"].items():
        text = text.replace(worker + "(", name + "(")
        text = re.sub(r"static inline (int|bool) " + name + r"\(",
                      r"__attribute__((noinline)) \1 " + name + "(", text)
    outlined = target / "outlined.c"
    outlined.write_text(text)
    if driver:
        driver = bench / driver
    else:
        driver = target / "main.c"
        shutil.copyfile(HERE / "utf16_driver.c", driver)
    flags = ["-O3", "-march=x86-64-v3"]
    main = target / "main.o"
    subprocess.run([args.cc, *flags, *c_path_flags(driver, stage), "-c", driver, "-o", main], check=True)
    vive = target / "vive.o"
    subprocess.run([args.cc, *flags, "-std=c11", "-I", core / "runtime", "-c", outlined, "-o", vive], check=True)
    stock = target / "stock.a"
    subprocess.run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                    "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort",
                    *rust_path_flags(bench / rust, stage.get("rust_source_path")), bench / rust, "-o", stock], check=True)
    for role, obj in (("vive", vive), ("rust", stock)):
        subprocess.run([args.cc, main, obj, "-ldl", "-lm", "-pthread", "-o", target / role], check=True)


def edit_program(args, stage, core, subject, harness, target):
    bench = harness / "bench"
    indexed = stage["kind"] == "indexed"
    name, entry, symbol, marker = (("workload", "mutate", "vive_indexed", "indexed_checkpoint") if indexed
                                   else ("replace", "replace_history", "vive_replace", "replacement_meter"))
    library = "indexed" if indexed else "replacement"
    text = relocate((bench / ("utf8-mutate/" + name + ".vive")).read_text(), subject, target)
    text = text.replace("private proc checkpoint in val phase:word val tag:word ok = err =\n  return ok\nend",
                        "private foreign trusted nounwind proc checkpoint c " + marker +
                        " in phase:word tag:word ok = err =")
    if stage.get("borrowed_donor"):
        text = text.replace("  call checkpoint 1 0 else opened\n  call utf8_str_get held whole from limit part else absent",
                            "  call utf8_str_get held whole from limit part else absent\n  call checkpoint 1 0 else close_part")
    observed = target / "metered.vive"
    observed.write_text(text)
    unit = target / "unit.c"
    export(core, observed, entry, symbol, unit, marked=True)
    bridge = target / ("checkpoint.c" if indexed else "bridge.c")
    bridge.write_text("#include <stdbool.h>\n#include <stdint.h>\nextern bool text_meter(uint64_t,uint64_t);\n"
                      "bool " + marker + "(uint64_t phase,uint64_t tag){return text_meter(phase==1,tag);}\n")
    flags = ["-O3", "-march=x86-64-v3"]
    objects = []
    for src in (unit, bridge, bench / "utf8-owned-bytes/meter.c"):
        obj = target / (src.stem + ".o")
        subprocess.run([args.cc, *flags, "-std=c11", "-I", core / "runtime", "-c", src, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", target / ("lib" + library + ".a"), *objects], check=True)
    cfg = []
    linkage = ["-L", target, "-l", "static=" + library]
    if stage["kind"] in ("replace-cpp", "replace-host"):
        cpp = target / "cpp.o"
        source = bench / "utf8-mutate/replace_cpp.cc"
        subprocess.run([args.cxx, *flags, "-std=c++20", *c_path_flags(source, stage), "-c", source, "-o", cpp],
                       check=True)
        cfg = ["--cfg", "compare_cpp"]
        linkage.extend(["-Clink-arg=" + str(cpp), "-Clink-arg=-lstdc++"])
    driver = bench / "utf8-mutate" / ("indexed_measure.rs" if indexed else "replace_measure.rs")
    subprocess.run([args.rustc, "--edition=2021", "-O", "-Ctarget-cpu=x86-64-v3", *cfg,
                    *rust_path_flags(driver, stage.get("rust_source_path")), driver, *linkage, "-o", target / "run"], check=True)


def program(args, versions, index):
    stage = DATA["stages"][index]
    spec = {k: stage[k] for k in ("kind", "source", "harness", "issuer", "symbol", "bindings", "borrowed_donor", "rust_source_path",
                                      "c_source_path")
            if k in stage}
    target = args.cache / "text-programs" / str(index)
    recipe = DATA["issuers"].get(stage["issuer"], {})
    if recipe.get("patch"):
        cache = retained_product_cache(args.cache, [(stage["issuer"], HERE / "issuers" / recipe["patch"])], target)
        target = cache / "text-programs" / str(index)
    with issuer_lock(target):
        receipt = target / "build.json"
        built = {"sources": spec, "tools": versions}
        if not receipt.is_file() or json.loads(receipt.read_text()) != built:
            target.mkdir(parents=True, exist_ok=True)
            core = compiler(args, stage["issuer"])
            subject, harness = source(args, stage["source"]), source(args, stage["harness"])
            if stage["kind"] in STANDALONE:
                standalone(args, stage, core, subject, harness, target)
            elif stage["kind"] in ("search", "whitespace"):
                compile_program(target, stage["kind"], subject / "bench", harness / "bench", core,
                                cc=args.cc, cxx=args.cxx, rustc=args.rustc, rust_source_path=stage.get("rust_source_path"))
            else:
                edit_program(args, stage, core, subject, harness, target)
            receipt.write_text(json.dumps(built, indent=2) + "\n")
    return {c["program"]: target / (c["program"] if stage["kind"] in STANDALONE else "run")
            for c in stage["cases"]}


def products(args, stages):
    args.cache = args.cache.resolve()
    versions = {k: subprocess.check_output([getattr(args, k), "--version"], text=True).splitlines()[0]
                for k in ("cc", "cxx", "rustc")}
    with ThreadPoolExecutor(max_workers=args.build_jobs) as pool:
        return dict(zip(stages, pool.map(partial(program, args, versions), stages), strict=True))


def options(parser):
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_REPO", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_TEXT_HISTORY_CACHE", ".research-cache/benchmarks/text-history")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--build-jobs", type=int, default=2)
