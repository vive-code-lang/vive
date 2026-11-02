"""Build the two original compiler sources from empty and incrementally populated Lake caches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.toolchain_sources import issuer_lock, prepare_core, restore_program

ARM_NAMES = {"seed": "seed_base", "N": "stock", "T": "candidate", "A": "stock", "S": "candidate"}


def fetch_revision(repo, revision):
    if subprocess.run(["git", "-C", repo, "cat-file", "-e", revision], stderr=subprocess.DEVNULL).returncode:
        subprocess.run(["git", "-C", repo, "fetch", "--depth=1", "--no-tags", "origin", revision], check=True)


def sources(repo, cache, manifest, roles):
    study = json.loads(manifest.read_text())
    revisions = {study["stock"]}
    if "seed" in roles:
        revisions.add(study["seed_base"])
    required_cores = [cache / "source" / role / "issuers" / study[ARM_NAMES[role]] / "revision" for role in roles]
    inputs = cache / "inputs" / study["stock"]
    if not inputs.is_dir() or not all(p.is_file() for p in required_cores):
        for revision in revisions:
            fetch_revision(repo, revision)
    cores = {}
    for role in roles:
        revision = study[ARM_NAMES[role]]
        args = {"base": study["stock"], "patch": manifest.parent / study["patch"]} if revision == study["candidate"] else {}
        cores[role] = prepare_core(repo, cache / "source" / role, revision, **args)
    with issuer_lock(inputs):
        if not inputs.is_dir():
            with TemporaryDirectory(dir=inputs.parent) as temp:
                tree = Path(temp) / "tree"
                for name in sorted({arg for case in study["commands"].values() for arg in case["argv"] if arg.endswith(".vive")}):
                    restore_program(repo, study["stock"], name, tree)
                tree.rename(inputs)
    return cores, inputs


def build(cache, cores, role, lake, threads):
    core = cores[role]
    output = core / ".lake/build/bin"
    receipt = cache / "builds" / (role + ".json")
    with issuer_lock(receipt):
        if receipt.is_file() and all((output / name).is_file() for name in ("nativeC", "vive")):
            return
        if role in ("A", "S") and not (core / ".lake").exists():
            shutil.copytree(cores["seed"] / ".lake", core / ".lake")
        files_before = sum(p.is_file() for p in (core / ".lake").rglob("*"))
        env = {**os.environ, "PATH": str(Path(lake).resolve().parent) + os.pathsep + os.environ["PATH"]}
        if threads:
            env["LEAN_NUM_THREADS"] = str(threads)
        begin = perf_counter_ns()
        with receipt.with_suffix(".log").open("w") as log:
            child = subprocess.run([lake, "build", "nativeC", "vive"], cwd=core, env=env, stdout=log, stderr=subprocess.STDOUT)
        if child.returncode:
            raise RuntimeError(f"Lake exited {child.returncode}. See {receipt.with_suffix('.log')}")
        result = {"role": role, "revision": (core.parent / "revision").read_text().strip(), "initial_lake_files": files_before,
                  "elapsed_ns": perf_counter_ns() - begin, "compiler_bytes": {k: (output / k).stat().st_size for k in ("nativeC", "vive")}}
        receipt.write_text(json.dumps(result, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", required=True, type=Path)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--lake")
    parser.add_argument("--threads", type=int)
    parser.add_argument("--jobs", type=int, default=1, help="independent compiler builds to run concurrently")
    parser.add_argument("--profile", choices=("quick", "original"), default="quick")
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    args.cache = args.cache or ROOT / ".research-cache/benchmarks" / json.loads(args.study.read_text())["id"]
    roles = ["seed", "N", "T", "A", "S"] if args.profile == "original" else ["N", "T"]
    cores, inputs = sources(args.repo, args.cache.resolve(), args.study.resolve(), roles)
    if not args.stage_only:
        lake = lake_for(cores["N"], args.lake)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for group in (roles[:3], roles[3:]):
                list(pool.map(lambda role: build(args.cache, cores, role, lake, args.threads), group))
    print(json.dumps({"inputs": str(inputs), "source": {k: str(v) for k, v in cores.items()}}))


if __name__ == "__main__":
    main()
