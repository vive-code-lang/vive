#!/usr/bin/env python3
"""Build the original upstream PQ component clients with two frozen Core issuers."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from prepare import HERE, RUST, application, issuer, stage

INPUT = HERE / "source/kernels"
# The captured distance client linked these four symbol names in this order.
SCORE_SYMBOL = {
    ("before", "clang"): "vive_old",
    ("after", "clang"): "vive_pq_distance",
    ("before", "gcc"): "vive_direct_old",
    ("after", "gcc"): "vive_direct_new",
}


def build(args):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    pristine = application(cache, args.rust_repo, args.rust_archive)
    source = cache / "component-application"
    out = cache / "components"
    out.mkdir(exist_ok=True)
    target = (args.target_dir or cache / "component-target").resolve()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), RUSTUP_TOOLCHAIN=args.toolchain,
               CC=args.clang, CXX=args.cxx)
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home.resolve())
    flags = ["-O3", "-march=native", "-fPIC"]
    objects, issuers = [], {}
    with (out / "build.log").open("w") as log:
        def run(command, **kwargs):
            print(" ".join(map(str, command)), file=log, flush=True)
            subprocess.run(command, env=env, stderr=log, check=True,
                           stdout=kwargs.pop("stdout", log), **kwargs)

        for label, directory in (("before", args.before_core), ("after", args.after_core)):
            core, revision = issuer(directory, label)
            issuers[label] = revision
            stage(pristine, source, label)
            for unit, procedure, exported in (("pq_table", "pq_table", "vive_distances"),
                                              ("pq_distance", "pq_distance", "vive_pq_distance")):
                original = source / f"crates/db/src/index/vector/quantize/{unit}.vive"
                body = original.read_bytes()
                if label == "after":
                    body = body.removeprefix(b"import storage\n")
                path = out / f"{label}-{unit}.vive"
                path.write_bytes(body)
                with (out / f"{label}-{unit}.c").open("wb") as stream:
                    run([core / ".lake/build/bin/nativeC", "export", path, procedure, exported],
                        cwd=core, stdout=stream)
            for flavor, compiler in (("clang", args.clang), ("gcc", args.gcc)):
                prefix = f"{label}-{flavor}"
                includes = ["-I", core / "runtime"]
                run([compiler, *flags, "-std=c11", *includes, "-shared", out / f"{label}-pq_table.c",
                     "-lm", "-o", out / (prefix + ".so")])
                obj = out / (prefix + "-distance.o")
                run([compiler, *flags, "-std=c11", *includes,
                     "-Dvive_pq_distance=" + SCORE_SYMBOL[label, flavor], "-c",
                     out / f"{label}-pq_distance.c", "-o", obj])
                objects.append(obj)
        run([args.cxx, *flags, "-std=c++20", "-ffp-contract=off", "-shared",
             INPUT / "table.cpp", "-o", out / "cpp-table.so"])
        obj = out / "cpp-distance.o"
        run([args.cxx, *flags, "-std=c++17", "-c", INPUT / "distance.cpp", "-o", obj])
        archive = out / "libpq_scores.a"
        run(["ar", "rcs", archive, *objects, obj])

        # Both captured manual tables call the same checked entry and scalar fallback.
        entry = out / "matched-entry.o"
        run([args.clang, *flags, "-std=c11", "-I", args.before_core.resolve() / "runtime",
             "-c", INPUT / "matched-entry.c", "-o", entry])
        cpp = out / "manual-cpp.o"
        rust = out / "manual-rust.o"
        run([args.cxx, *flags, "-std=c++20", "-ffp-contract=off", "-c", INPUT / "hand.cpp", "-o", cpp])
        run([args.rustc, "--edition=2021", "--crate-type=lib", "--emit=obj",
             "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort", "-Crelocation-model=pic",
             INPUT / "hand.rs", "-o", rust])
        for name, body in (("manual-cpp", cpp), ("manual-rust", rust)):
            run([args.clang, "-shared", entry, body, "-lm", "-o", out / (name + ".so")])

        stage(pristine, source, "stock")
        for name in ("table", "distance"):
            example = "vive_pq_" + name
            shutil.copyfile(INPUT / (name + ".rs"), source / f"crates/db/examples/{example}.rs")
            command = [args.cargo, "rustc", "--locked", "--release", "--jobs", str(args.jobs),
                       "-p", "db", "--example", example, "--no-default-features", "--features", "native"]
            if args.offline:
                command.append("--offline")
            if name == "distance":
                command += ["--", "-C", "link-arg=" + str(archive)]
            run(command, cwd=source)
            shutil.copy2(target / "release/examples" / example, out / name)
    return {"rust_base": RUST, "issuers": issuers, "native_flags": flags,
            "toolchains": {name: subprocess.check_output([cmd, "--version"], text=True, env=env).splitlines()[0]
                           for name, cmd in (("clang", args.clang), ("gcc", args.gcc), ("clang++", args.cxx),
                                             ("rustc", args.rustc))},
            "products": str(out)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(".research-cache/benchmarks/defradb-services/diskann"))
    upstream = p.add_mutually_exclusive_group()
    upstream.add_argument("--rust-repo", type=Path)
    upstream.add_argument("--rust-archive", type=Path)
    p.add_argument("--before-core", type=Path, required=True)
    p.add_argument("--after-core", type=Path, required=True)
    p.add_argument("--cargo-home", type=Path)
    p.add_argument("--target-dir", type=Path)
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--toolchain", default="1.99.1")
    p.add_argument("--clang", default="clang")
    p.add_argument("--gcc", default="gcc")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--offline", action="store_true")
    args = p.parse_args()
    report = json.dumps(build(args), indent=2) + "\n"
    (args.cache / "components/setup.json").write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
