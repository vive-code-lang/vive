"""Repository inputs and native compilation for bounded DefraDB studies."""
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
PORT = ROOT / "ports/defradb"
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
RESEARCH = ROOT / "docs/vive/research/defradb-2026-10-25"


def run(*argv, **kw):
    result=subprocess.run(argv,capture_output=True,text=True,**kw)
    if result.returncode:
        raise RuntimeError(f"{argv[0]} exited {result.returncode}: {result.stderr.strip()}")
    return result.stdout


def load(path):
    return json.loads(Path(path).read_text())


def common_root():
    return Path(run("git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir").strip()).parent


def select_core(args):
    options = [args.core] if args.core else [ROOT / "core", common_root() / "core"]
    for core in options:
        if (core / ".lake/build/bin/nativeC").is_file():
            return core.resolve()
    raise SystemExit("Supply --core pointing to a built Core checkout with .lake/build/bin/nativeC.")


def rust_repo(args):
    repo = (args.rust_repo or common_root() / ".research-cache/defradb-rust-substitution").resolve()
    run("git", "-C", repo, "cat-file", "-e", PIN + "^{commit}")
    return repo


def export(core, source, proc, symbol, directory):
    unit = directory / (symbol + ".c")
    with unit.open("w") as out:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", source, proc, symbol], stdout=out, check=True)
    return unit


def library(core, sources, output):
    run(os.environ.get("CC", "clang"), "-std=c11", "-O3", "-fPIC",
        "-dynamiclib" if platform.system() == "Darwin" else "-shared", "-I", core / "runtime",
        *sources, core / "runtime/runtime.c", "-o", output)


def check_cli(path, label):
    if path is None or not path.is_file():
        raise SystemExit(f"{label} needs a saved pinned application binary. Pass its path to the study.")
    return path.resolve()
