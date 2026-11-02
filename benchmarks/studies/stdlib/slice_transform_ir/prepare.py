"""Prepare the historical slice clone, fill and range-transform instruction clients."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.footprints.objects import git_files, issuer_source

PROFILES = {
    "clone": ("slice-clone", "1f8e5a510e561b7cac64804dde781b42e69667ea",
              "943f4c94ac3f81b201289ef0a77371a2e84fe7ff", "measure.py", "clang-clone.tsv",
              (("words", "direct"), ("owners", "fresh"))),
    "fill": ("slice-fill", "676edd1378a56414ba874eebc25673ed03c00347",
             "e6af1622d94726b0408144dc4436f5f486fc7d30", "measure.py", "native-fill.tsv",
             (("words", "all-pattern"), ("owners", "clone-from-reuse"))),
    "range-scalar": ("slice-range-transforms", "1f8e5a510e561b7cac64804dde781b42e69667ea",
                     "943f4c94ac3f81b201289ef0a77371a2e84fe7ff", "range_cost.py", "clang-ranges.tsv",
                     (("word", "copy-right-overlap"), ("owner", "siblings-reverse"))),
    "range-checked-copy": ("slice-range-transforms", "8217c55a65dbf85d1b2d961564a3b007a9aa189f",
                           "72d9d919e69a25801bc1441d54d7b41fabdf702b", "range_cost.py",
                           "scalar-copy-ranges.tsv", (("word", "copy-right-overlap"), ("owner", "siblings-reverse"))),
}
WORKER = "core/bench/slice-match/query-only/Worker.lean"
COUNTER = "core/bench/owned-vector/scoped_ir.py"


def source_inputs(profile, cache, repo):
    family, pin, issuer, script, table, _ = PROFILES[profile]
    source = cache / "sources" / profile
    receipt = source / "source.json"
    if not receipt.is_file():
        git_files(repo, pin, [f"core/bench/{family}", "core/std", WORKER, COUNTER], source)
        receipts = {name: subprocess.check_output(["git", "-C", repo, "rev-parse", revision], text=True).strip()
                    for name, revision in [("source", pin), ("issuer", issuer)]}
        receipt.write_text(json.dumps(receipts, indent=2) + "\n")
    return (source / "core").resolve()


def prepare(profile, cache, repo, lake, supplied, rustc):
    cache.mkdir(parents=True, exist_ok=True)
    source = source_inputs(profile, cache, repo)
    family, pin, issuer, operator, table, quick = PROFILES[profile]
    products = cache / "products" / profile
    with (cache / (profile + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (products / "actors.json").is_file():
            return source, products
        if supplied:
            core = supplied.resolve()
        else:
            core = issuer_source("slice-transforms", issuer, cache / "issuers", repo)
            if not (core / "FrontendMain.lean").is_file():
                git_files(repo, issuer, ["core/FrontendMain.lean"], core.parent)
        bins = core / ".lake/build/bin"
        if not all((bins / name).is_file() for name in ("nativeC", "vive")):
            with (cache / (issuer + ".lock")).open("a") as issuer_lock:
                fcntl.flock(issuer_lock, fcntl.LOCK_EX)
                # Lean 4.19 can reach Host.lean before either nested output directory exists.
                if (core / "Vive/Values/Reference/Host.lean").is_file():
                    for output in ("lib/lean", "ir"):
                        (core / ".lake/build" / output / "Vive/Values/Reference").mkdir(parents=True, exist_ok=True)
                subprocess.run([lake, "build", "nativeC", "vive"], cwd=core, check=True)
        env = os.environ | {"LEAN_PATH": str(core / ".lake/build/lib/lean"), "RUSTC": rustc}
        products.parent.mkdir(parents=True, exist_ok=True)
        stage = products.with_name(products.name + ".building")
        if stage.exists():
            shutil.rmtree(stage)
        subprocess.run([sys.executable, "-I", "-S", "-B", HERE / "capture.py", profile,
                        source, core, stage], env=env, check=True)
        stage.rename(products)
    return source, products


def options(parser):
    parser.add_argument("profile", choices=PROFILES)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(".research-cache/bench-studies/slice-transform-ir"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--issuer-core", type=Path, help="an existing build of this profile's pinned compiler")
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    cache, repo = args.cache.resolve(), args.repo.resolve()
    if args.stage_only:
        print(source_inputs(args.profile, cache, repo))
    else:
        print(prepare(args.profile, cache, repo, args.lake, args.issuer_core, args.rustc)[1])
