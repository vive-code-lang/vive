"""Stage and issue the original finite-job checkers with their Lean 4.19 compiler."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[4]
DESIGN = Path("design/protocol-obligations/closed-jobs")
sys.path.insert(0, str(ROOT / "core" / DESIGN))
from native_checker import COMPARISON_MODULES, MODELS, build_screen

DESIGN_MODULES = {
    "baseline": ("ClosedJobs", "Screen"),
    "comparison": COMPARISON_MODULES,
}
REVISIONS = {
    "baseline": "68f0f8af313b8aead8ced35a7efa267e9fce15b5",
    "comparison": "6853363f7002855defc86edb9eb5cbccea282990",
}
MEASURED = {
    "baseline": "af48c015e73c5ee537a9fc53d3c8571714591162",
    "comparison": "3bf186376a092f7d7cb778f2c7a785b2bfb1cd2c",
}


def stage(repo, cache, role):
    revision = REVISIONS[role]
    target = cache / "sources" / revision
    if target.is_dir():
        return target / "core"
    target.parent.mkdir(parents=True, exist_ok=True)
    available = subprocess.run(["git", "-C", repo, "cat-file", "-e", revision + "^{commit}"],
                               stderr=subprocess.DEVNULL)
    if available.returncode:
        subprocess.run(["git", "-C", repo, "fetch", "--no-tags", "--depth=1", "origin", revision], check=True)
    paths = ["LICENSE", "NOTICE", "core/lean-toolchain", "core/" + str(DESIGN),
             *(f"core/Vive/{name}.lean" for name in MODELS)]
    with TemporaryDirectory(dir=target.parent) as scratch:
        scratch = Path(scratch)
        archive = scratch / "sources.tar"
        subprocess.run(["git", "-C", repo, "archive", "--output", archive, revision, *paths], check=True)
        tree = scratch / "tree"
        tree.mkdir()
        with tarfile.open(archive) as files:
            files.extractall(tree, filter="data")
        try:
            tree.rename(target)
        except OSError:
            if not target.is_dir():
                raise
    return target / "core"


def lean_tool(lean, core):
    command = lean or shutil.which("lean")
    if not command:
        raise SystemExit("Pass --lean /path/to/lean-4.19.0/bin/lean to build the closed-job checkers.")
    prefix = Path(subprocess.check_output([command, "--print-prefix"], cwd=core, text=True).strip())
    compiler = prefix / "bin/lean"
    version = subprocess.check_output([compiler, "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise SystemExit(f"The closed-job producers use Lean 4.19.0. Selected {version}")
    return compiler, version


def issue(repo, cache, role, lean):
    core = stage(repo, cache, role)
    target = cache / "products" / f"{platform.system()}-{platform.machine()}" / REVISIONS[role]
    target.parent.mkdir(parents=True, exist_ok=True)
    with (target.parent / f"{role}.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (target / "closed-screen").is_file():
            return target / "closed-screen"
        compiler, version = lean_tool(lean, core)
        with TemporaryDirectory(dir=target.parent) as scratch:
            build = Path(scratch) / "issued"
            build.mkdir()
            env = {**os.environ, "LEAN_PATH": str(build), "LEAN_NUM_THREADS": "1"}
            commands = []

            def run(label, argv, environment):
                start = perf_counter_ns()
                result = subprocess.run(argv, cwd=core, env=environment, stdout=subprocess.PIPE,
                                        stderr=subprocess.PIPE, text=True)
                commands.append({"label": label, "argv": list(map(str, argv)), "elapsed_ns": perf_counter_ns()-start,
                                 "exit": result.returncode, "stdout": result.stdout, "stderr": result.stderr})
                if result.returncode:
                    raise RuntimeError(f"{label} failed\n{result.stdout}{result.stderr}")
                return result.stdout

            _, proof = build_screen(core, core / DESIGN, build, compiler, env, run, DESIGN_MODULES[role])
            (build / "proof.log").write_text(proof)
            receipt = {"role": role, "public_source": REVISIONS[role], "historical_source": MEASURED[role],
                       "compiler": version, "commands": commands}
            (build / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")
            build.rename(target)
    return target / "closed-screen"


def absolute_path(value):
    return Path(value).expanduser().resolve()


def arguments(parser):
    parser.add_argument("--repo", type=absolute_path, default=ROOT, help="Vive Git checkout containing the published sources")
    parser.add_argument("--cache", type=absolute_path, default=ROOT / ".research-cache/benchmarks/closed-jobs")
    parser.add_argument("--lean", type=absolute_path, help="Lean 4.19.0 executable")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument("--role", choices=DESIGN_MODULES, action="append")
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    for role in args.role or DESIGN_MODULES:
        path = stage(args.repo, args.cache, role) if args.stage_only else issue(args.repo, args.cache, role, args.lean)
        print(role, path)
