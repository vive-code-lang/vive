# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure individual standard library edits with a fixed compiler and workload."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from . import placement
from .build import command, toolchain
from .catalog import MODULE


PATCHES = MODULE / "studies/core/stdlib_variants"
GROUPS = {
    "48c3600fa1939bf5095aa952906e435182a9d691": [
        ("btree-low-first", "btree-retain-region-*"),
        ("btree-high-first", "btree-retain-region-*"),
        ("map-direct", "hash-map-owned-*"),
        ("sha1-pairs", "db-docid-v5-stored-journal*"),
    ],
    "20134e092b5cbfcc20bdda48b3133e3ea3b90ce2": [
        ("btree-edge", "btree-retain-region-*"),
        ("lookup-grid", "lookup-*-native"),
    ],
}


def stock(tree, python):
    revision = command(["git", "-C", tree, "rev-parse", "HEAD"]).strip()
    wheel = toolchain(python.absolute(), None)
    if wheel.provenance["revision"] != revision:
        raise ValueError(f"Use the wheel built from {revision}")
    return revision, wheel.stdlib.parent


def environment(root, python, package):
    command([python, "-I", "-m", "venv", "--without-pip", root])
    interpreter = root / "bin/python"
    site = Path(command([interpreter, "-I", "-c", "import sysconfig; print(sysconfig.get_path('purelib'))"]).strip())
    metadata = next(package.parent.glob("vive_compiler-*.dist-info"))
    for source in (package, metadata):
        shutil.copytree(source, site / source.name)
    return interpreter, site / package.name / "std"


def main():
    args = placement.arguments(__doc__)
    os.environ.pop("VIVE_LIBRARY_ROOT", None)
    baseline, _ = stock(*args.before)
    revision, package = stock(*args.after)
    if revision != baseline or revision not in GROUPS:
        raise ValueError("Use the same stock revision for both study inputs. See the library study guide.")
    tree, python = args.after
    with TemporaryDirectory(prefix="vive-variants-") as temp:
        interpreter, std = environment(Path(temp) / "venv", python, package)
        for name, pattern in GROUPS[revision]:
            patch = PATCHES / (name + ".patch")
            target = args.out / name
            command(["git", "-C", std, "apply", "-p3", patch])
            placement.measure(args.before, (tree, interpreter), [pattern], target, args.smoke)
            shutil.copyfile(patch, target / "change.patch")
            command(["git", "-C", std, "apply", "-R", "-p3", patch])


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc))
