"""Issue the intermediate safe Rust tail built before short-word selection."""
import gzip
import json
import os
from pathlib import Path
import subprocess

from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock
from benchmarks.studies.defradb.regolith_order.issuers import HERE, HISTORY, source_tree


def export(args):
    predecessor = source_tree(args, "tail")
    tree = args.cache / "issuers/borrowed-tail"
    core = tree / "core"
    with issuer_lock(tree):
        if not (tree / "source.json").exists():
            core.mkdir(parents=True, exist_ok=True)
            subprocess.run(["cp", "-a", "--reflink=auto", str(predecessor) + "/.", core], check=True)
            patch = gzip.decompress((HERE / "source/compiler/borrowed-tail.patch.gz").read_bytes())
            apply_patch(tree, patch, "--whitespace=nowarn")
            env = os.environ | {"PATH": str(Path(args.lake).resolve().parent) + os.pathsep + os.environ["PATH"]}
            subprocess.run([args.lake, "build", "nativeRust"], cwd=core, env=env, check=True)
            source = {"base": HISTORY["stages"]["tail"], "experiment": "safe Rust fieldSpan before short-word selection"}
            (tree / "source.json").write_text(json.dumps(source) + "\n")
    inputs = args.cache / "checked-inputs" / HISTORY["checked_source"]
    standard = inputs / "core/std"
    with issuer_lock(inputs):
        if not (standard / "byte_order.vive").is_file():
            archive(args.repo, HISTORY["checked_source"], ["core/std"], inputs)
    return subprocess.check_output([core / ".lake/build/bin/nativeRust", "export", standard / "byte_order.vive",
                                    "byte_compare"], cwd=core, env=os.environ | {"VIVE_STDLIB": str(standard)})
