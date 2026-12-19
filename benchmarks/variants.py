# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure individual standard library edits using the draft 519 compiler."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from . import placement
from .build import command, toolchain
from .catalog import MODULE


BASE = "48c3600fa1939bf5095aa952906e435182a9d691"
PATCHES = MODULE / "studies/core/stdlib_variants"
GROUPS = [
    (("btree-original", "btree-frame"), ["btree-retain-region-*"]),
    (("map-contains", "map-lookup"), ["hash-map-owned-*"]),
    (("sha1-inline", "sha1-group", "sha1-both"), ["db-docid-v5-stored-journal*"]),
]


def stock(tree, python):
    revision = command(["git", "-C", tree, "rev-parse", "HEAD"]).strip()
    wheel = toolchain(python.absolute(), None)
    if revision != BASE or wheel.provenance["revision"] != BASE:
        raise ValueError(f"Use the source tree and wheel from {BASE}")
    return wheel.stdlib.parent


def environment(root, python, package):
    command([python, "-I", "-m", "venv", "--without-pip", root])
    interpreter = root / "bin/python"
    site = Path(command([interpreter, "-I", "-c", "import sysconfig; print(sysconfig.get_path('purelib'))"]).strip())
    metadata = next(package.parent.glob("vive_compiler-*.dist-info"))
    for source in (package, metadata):
        shutil.copytree(source, site / source.name)
    return interpreter, site / package.name / "std"


def instructions(out, key, arm, obj):
    args = ["otool", "-tvV"] if placement.MAC else ["objdump", "-dr"]
    text = command([*args, obj.name], cwd=obj.parent)
    (out / f"{key}-{arm}.txt").write_text(text)


def main():
    args = placement.arguments(__doc__)
    os.environ.pop("VIVE_LIBRARY_ROOT", None)
    stock(*args.before)
    package = stock(*args.after)
    tree, python = args.after
    with TemporaryDirectory(prefix="vive-variants-") as temp:
        interpreter, std = environment(Path(temp) / "venv", python, package)
        for variants, cases in GROUPS:
            for name in variants:
                patch = PATCHES / (name + ".patch")
                target = args.out / name
                command(["git", "-C", std, "apply", "-p3", patch])
                placement.measure(args.before, (tree, interpreter), cases, target, args.smoke, inspect=instructions)
                shutil.copyfile(patch, target / "change.patch")
                command(["git", "-C", std, "apply", "-R", "-p3", patch])


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc))
