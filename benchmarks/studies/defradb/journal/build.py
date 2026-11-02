#!/usr/bin/env python3
"""Rebuild the historical wide store and its UTF-8 reference from public Git and retained source."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ISSUERS = {
    "reference": "95bbf8d7d6dfd02b203fd05a9594a04b82e7001e",
    "linear-held": "ee48fb633374198d67b1585c3219c88d9526717a",
    "linear-new": "7a0b04bbe1860a3fa6cc36acebb58abf4ff4a4b6",
    "predicate-held": "ee7c677ec20824d5b365b1afe42a7f342002359d",
    "predicate-new": "7e453f7c8d0893728c845fafac25cf855fb50ff2",
    "word-circuit-held": "74e1b9c5bfb65b6eb15e8699e9dd4b1180b659ec",
    "word-circuit-new": "63759994e2b1698f22b8b173dd0c613299d8137c",
}
PACKAGE = ("LICENSE", "NOTICE", "core/Vive", "core/NativeMain.lean", "core/lakefile.toml",
           "core/lake-manifest.json", "core/lean-toolchain", "core/std", "core/runtime")


def archive(repo, revision, paths, destination):
    destination.mkdir(parents=True, exist_ok=True)
    with subprocess.Popen(["git", "-C", repo, "archive", revision, *paths],
                          stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode="r|") as tar:
            tar.extractall(destination, filter="data")
        if proc.wait():
            raise RuntimeError(f"git archive {revision} failed")


def stage(repo, work):
    inventory = json.loads((HERE / "source/inventory.json").read_text())
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temporary:
        source = Path(temporary)
        archive(repo, inventory["public_base"], ["LICENSE", "NOTICE", *inventory["base_paths"]], source)
        subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "source/wide-store.patch"],
                       cwd=source, check=True)
        shutil.copytree(source, work / "consumer", dirs_exist_ok=True)
    for role, revision in ISSUERS.items():
        archive(repo, revision, PACKAGE, work / "issuers" / role)
    (work / "staged").write_text(inventory["workload_revision"] + "\n")


def compiler(work, role, lake):
    core = work / "issuers" / role / "core"
    exe = core / ".lake/build/bin/nativeC"
    if not exe.is_file():
        subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
    return core, exe


def link_clients(product, natural, cc):
    for filename, name in (("store_open.c", "inspect"), ("reopen_bench.c", "reopen")):
        subprocess.run([cc, "-O2", "-std=c11", "-I", natural, HERE / "clients" / filename,
                        "-L", product, "-Wl,-rpath,$ORIGIN", "-lnatural_store", "-o", product / name],
                       check=True)


def build_role(work, role, lake):
    core, native = compiler(work, role, lake)
    consumer = work / "consumer"
    natural = consumer / "ports/defradb/natural_blockstore"
    products = work / "products"
    compilers = ("clang-18",) if role == "reference" or role.startswith("word-circuit") else ("clang-18", "gcc-13")
    # The original script includes the consumer's core/runtime. Each measured
    # export also needs its matching issuer's runtime intrinsics.
    env = {**os.environ, "CPATH": str(core / "runtime"), "VIVE_STDLIB": str(core / "std")}
    epoch, arm = role.rsplit("-", 1) if role != "reference" else ("linear", "reference")
    for cc in compilers:
        product = products / "store" / epoch / cc / arm
        subprocess.run(["sh", natural / "build.sh", core, product], env={**env, "CC": cc}, check=True)
        link_clients(product, natural, cc)
        if role == "reference":
            # All original reference drivers loaded the same 95bb Clang library.
            for other, driver in (("linear", "gcc-13"), ("predicate", "gcc-13"),
                                  ("predicate", "clang-18"), ("word-circuit", "clang-18")):
                other_dir = products / "store" / other / driver / "reference"
                other_dir.mkdir(parents=True, exist_ok=True)
                shutil.copy2(product / "libnatural_store.so", other_dir / "libnatural_store.so")
                link_clients(other_dir, natural, driver)
        if epoch == "predicate":
            text = products / "titles" / cc / arm
            text.mkdir(parents=True, exist_ok=True)
            source = consumer / "ports/defradb/bootstrap_typed_fields/utf8.vive"
            unit = text / (arm + ".c")
            bench = text / "bench.c"
            shutil.copyfile(HERE / "clients/titles_bench.c", bench)
            with unit.open("wb") as output:
                subprocess.run([native, "export", source, "valid_utf8", "vive_valid_utf8"],
                               env=env, stdout=output, check=True)
            subprocess.run([cc, "-O3", "-std=c11", "-I", core / "runtime",
                            bench, unit, "-o", text / "validate"], check=True)


def rust_title(work, rustc):
    product = work / "products/titles/rust"
    product.mkdir(parents=True, exist_ok=True)
    lib = product / "libutf8_stock.a"
    bench = product / "bench.c"
    source = product / "rust.rs"
    shutil.copyfile(HERE / "clients/titles_bench.c", bench)
    shutil.copyfile(HERE / "clients/titles_rust.rs", source)
    subprocess.run([rustc, "--crate-type", "staticlib", "-C", "opt-level=3", source, "-o", lib], check=True)
    subprocess.run(["clang-18", "-O3", "-std=c11", bench, lib,
                    "-ldl", "-lpthread", "-lm", "-o", product / "validate"], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=("stage", "build"))
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--role", action="append", choices=(*ISSUERS, "rust"))
    args = parser.parse_args()
    work = args.work.resolve()
    if args.step == "stage" or not (work / "staged").is_file():
        stage(args.repo.resolve(), work)
    if args.step == "build":
        for role in args.role or (*ISSUERS, "rust"):
            if role == "rust":
                rust_title(work, args.rustc)
            else:
                build_role(work, role, args.lake)


if __name__ == "__main__":
    main()
