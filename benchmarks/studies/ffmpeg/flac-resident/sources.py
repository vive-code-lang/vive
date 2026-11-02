#!/usr/bin/env python3
"""Recover the pinned FLAC providers and their Core compiler from public Git history."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
INVENTORY = json.loads((HERE / "sources/inventory.json").read_text())
ISSUERS = {
    "integer": INVENTORY["integer"],
    "ieee": INVENTORY["ieee"],
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": INVENTORY["public"],
}


def archive(repo, revision, paths, dest):
    dest.mkdir(parents=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as scratch:
        name = Path(scratch) / "source.tar"
        subprocess.run(["git", "-C", repo, "archive", "--output", name, revision,
                        "LICENSE", "NOTICE", *paths], check=True)
        subprocess.run(["tar", "-xf", name, "-C", dest], check=True)


def patch(tree, name):
    subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "sources" / (name + ".patch")],
                   cwd=tree, env={**os.environ, "GIT_CEILING_DIRECTORIES": str(tree.parent)}, check=True)


def cached(tree, revision):
    receipt = tree / "revision"
    return receipt.is_file() and receipt.read_text().strip() == revision


def stage_ports(repo, sources):
    sources.mkdir(parents=True, exist_ok=True)
    previous = None
    for name, revision in INVENTORY["providers"].items():
        target = sources / name
        if not cached(target, revision):
            with tempfile.TemporaryDirectory(dir=sources) as scratch:
                tree = Path(scratch) / "source"
                if previous is None:
                    archive(repo, INVENTORY["public"], INVENTORY["public_port_paths"], tree)
                else:
                    shutil.copytree(previous, tree)
                patch(tree, name)
                (tree / "revision").write_text(revision + "\n")
                tree.rename(target)
        previous = target


def compiler_source(repo, sources, name):
    revision = ISSUERS[name]
    target = sources / ("compiler-" + name)
    if not cached(target, revision):
        with tempfile.TemporaryDirectory(dir=sources) as scratch:
            tree = Path(scratch) / "source"
            if name == "ieee":
                archive(repo, INVENTORY["ieee_base"], INVENTORY["public_compiler_paths"], tree)
                patch(tree, "ieee-compiler")
            else:
                paths = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only",
                                                 revision, "core"], text=True).splitlines()
                paths = [p for p in paths if p.startswith(("core/Vive/", "core/runtime/"))
                         or p in {"core/NativeMain.lean", "core/lakefile.toml", "core/lake-manifest.json",
                                  "core/lean-toolchain", "core/std/structural_keys.vive"}]
                archive(repo, revision, paths, tree)
            (tree / "revision").write_text(revision + "\n")
            tree.rename(target)
    return target / "core"
