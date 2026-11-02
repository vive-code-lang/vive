#!/usr/bin/env python3
"""Restore the original PCM nativeC sources from the public Vive history."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
INVENTORY = json.loads((HERE / "inventory.json").read_text())
PARENT = INVENTORY["source_parent"]


def apply_patch(tree, patch):
    subprocess.run(["git", "apply", "--whitespace=nowarn", str(patch.resolve())],
                   cwd=tree, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(tree.parent)), check=True)


def copy_sources(source, dest, paths):
    for path in paths:
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / path, target)


def public_parent(repo, archive, tree):
    if archive is None:
        subprocess.run([sys.executable, HERE.parents[1] / "prepare.py", "stage", PARENT["key"],
                        "--repo", repo, "--sources", tree], check=True)
        return tree / PARENT["key"]

    donor = json.loads((HERE / PARENT["inventory"]).read_text())[PARENT["key"]]
    paths = set(donor["files"]) | {"LICENSE", "NOTICE"}
    with tarfile.open(archive) as package:
        for item in package:
            path = item.name.partition("/")[2]
            if path in paths and item.isfile():
                target = tree / path
                target.parent.mkdir(parents=True, exist_ok=True)
                with package.extractfile(item) as src, target.open("wb") as dst:
                    shutil.copyfileobj(src, dst)
    apply_patch(tree, HERE / PARENT["patch"])
    return tree

def restore(parent_tree, output, pins):
    """Restore each requested issuer from its recorded parent without altering siblings."""
    output.mkdir(parents=True, exist_ok=True)
    needed = set(pins)
    for name in reversed(INVENTORY["patch_order"]):
        if name in needed:
            needed.add(INVENTORY["issuers"][name]["parent"])
    with tempfile.TemporaryDirectory(dir=output) as temp:
        sources = {PARENT["key"]: parent_tree}
        for name in INVENTORY["patch_order"]:
            if name not in needed:
                continue
            issuer = INVENTORY["issuers"][name]
            staged = Path(temp) / name
            copy_sources(sources[issuer["parent"]], staged, issuer["files"])
            apply_patch(staged, HERE / issuer["patch"])
            (staged / "revision").write_text(issuer["revision"] + "\n")
            sources[name] = staged
        for name in pins:
            target = output / name
            marker = target / "revision"
            if marker.is_file() and marker.read_text().strip() == INVENTORY["issuers"][name]["revision"]:
                continue
            sources[name].rename(target)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    public = parser.add_mutually_exclusive_group()
    public.add_argument("--repo", type=Path, default=Path.cwd(), help="ordinary Vive Git checkout")
    public.add_argument("--public-archive", type=Path, help="GitHub source tarball of the inventory's public base")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("pins", nargs="*", help="short issuer IDs (default: all four)")
    args = parser.parse_args()
    pins = args.pins or list(INVENTORY["issuers"])
    unknown = set(pins) - INVENTORY["issuers"].keys()
    if unknown:
        parser.error("unknown issuer " + ", ".join(sorted(unknown)))
    with tempfile.TemporaryDirectory() as temp:
        tree = Path(temp)
        parent = public_parent(args.repo, args.public_archive, tree)
        restore(parent, args.output, pins)


if __name__ == "__main__":
    main()
