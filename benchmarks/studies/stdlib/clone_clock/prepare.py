"""Reissue the checked clone clients with their original source and compiler revisions."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import shutil

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.footprints.objects import git_files
from benchmarks.studies.stdlib.stable_retain.prepare import producer_source, read, stage_issuer

PROFILES = {
    "cursor": ("eda45ac8d05707fcc71ee60f2dc68d3f96ea891f", "f35ec1b5a93b9c941edfdb3a02ab4804bd7d31c3"),
    "borrowed": ("24cfc71806474c58de1cfd0fe24081b79d134f21", "8cb65a788aa7578ab5f64380bd519999200d35c7"),
}


def options(parser):
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/clone-clock")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--issuer", type=Path, help="prepared historical Core with nativeC, vive and runtime")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")


def build(args, *, instructions=False):
    source, issuer = PROFILES[args.family]
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    roles = ("cursor", "borrowed") if args.family == "borrowed" else ("cursor",)
    products = cache / ("counter-products" if instructions else "products") / args.family
    with (cache / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if all((products / r / "profile.json").exists() for r in roles):
            return products
        if args.issuer:
            core = args.issuer.resolve()
            for target in ("nativeC", "vive"):
                if not (core / ".lake/build/bin" / target).is_file():
                    raise FileNotFoundError(core / ".lake/build/bin" / target)
        else:
            core = stage_issuer(args.repo, cache / "issuers" / issuer, issuer, read("issuer-patches"))
            if not all((core / ".lake/build/bin" / target).is_file() for target in ("nativeC", "vive")):
                subprocess.run([args.lake, "build", "nativeC", "vive"], cwd=core, check=True)
        origin = cache / "sources" / source
        fixture = origin / "core/bench/clone-from-slice"
        if not (origin / "core/bench/slice-fill/item.vive").is_file():
            git_files(args.repo, source, ["core/std", "core/bench/clone-from-slice", "core/bench/slice-fill/item.vive"], origin)
        # The source checkout is a Git archive. Use the same retained operator with
        # its two checkout metadata queries bound to the revisions actually staged.
        program = producer_source(fixture, {"fixture": source, "source": source}, issuer, core, False, False)
        operator = fixture / "clock-producer.py"
        operator.write_text(program)
        env = os.environ | {"CC": args.cc, "CXX": args.cxx, "RUSTC": args.rustc,
                            "VIVE_STDLIB": str(origin / "core/std")}
        products.mkdir(parents=True, exist_ok=True)
        for role in roles:
            destination = products / role
            if (destination / "profile.json").is_file():
                continue
            if destination.exists():
                shutil.rmtree(destination)
            try:
                bootstrap = ("import runpy,sys;from pathlib import Path;"
                             "sys.path.insert(0,str(Path(sys.argv[1]).parent));"
                             "sys.argv=sys.argv[1:];runpy.run_path(sys.argv[0],run_name='__main__')")
                args0 = [sys.executable, "-I", "-S", "-B", "-c", bootstrap, operator, core, destination]
                if role == "borrowed":
                    args0.append("--borrowed")
                if instructions:
                    args0.append("--instructions")
                subprocess.run(args0, env=env, check=True)
                info = json.loads((destination / "profile.json").read_text())
                if info["source"] != source or info["issuer"] != issuer:
                    raise ValueError(f"unexpected clone producer revisions: {info}")
            except BaseException:
                shutil.rmtree(destination, ignore_errors=True)
                raise
    return products


def actors(family, products):
    if family == "cursor":
        return {r: products / "cursor" / r for r in ("vive", "cpp", "rust")}
    return {"borrowed": products / "borrowed/vive", "cursor": products / "cursor/vive",
            "rust": products / "borrowed/rust"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=PROFILES)
    options(parser)
    args = parser.parse_args()
    print(build(args))
