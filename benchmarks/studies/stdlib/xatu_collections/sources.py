"""Restore the checked private subjects on their public stdlib source base."""
from pathlib import Path
import os
import shutil
import subprocess

from benchmarks.studies.defradb.fifo_build import git_archive

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCES = HERE / "sources"
BASE = "5c81ea28db950439b2573de9ad3279ebfb7bca5b"
PACKED_BASE = "d4f386774be4aec710aa79c602b7401e2e55736f"
RECORD_INITIAL = "74cb6c6f71ca7ac8671180d4bf7cd06db73181ef"
COMMON_PATHS = ("core/std", "core/runtime", "core/bench/owned-vector/owner_trace.h")
RECORD_PATHS = ("core/std/record_span.vive", "core/bench/mutable-records/borrowed.vive")


def source_revision(variant):
    if variant == "packed": return PACKED_BASE
    if variant == "record-initial": return RECORD_INITIAL
    return BASE


def source_paths(variant):
    if variant.startswith("record-"): return RECORD_PATHS
    if variant == "packed": return (*COMMON_PATHS, "core/bench/btree-order")
    if variant == "removal": return (*COMMON_PATHS, "core/bench/packed-lookup")
    return COMMON_PATHS


def restore(out, variant, *, storage_directive):
    history = Path(os.environ.get("VIVE_BENCH_HISTORY_DIR", ROOT))
    revision, paths = source_revision(variant), source_paths(variant)
    export = history / revision
    if export.is_dir():
        for path in paths:
            if (export / path).is_dir():
                shutil.copytree(export / path, out / path, dirs_exist_ok=True)
            else:
                (out / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(export / path, out / path)
    else:
        git_archive(history, revision, out, *paths)
    bench = out / "core/bench"
    if variant in {"eager", "eight", "four"}:
        donor, target = SOURCES / "defaults", bench / "hash-storage"
        target.mkdir(exist_ok=True)
        for entry in donor.glob("*.vive"):
            shutil.copyfile(entry, target / entry.name)
        if variant != "eager":
            for patch in sorted(donor.glob("*.patch")):
                apply(out, patch)
        if variant == "four":
            table = out / "core/std/owned_hash_map.vive"
            text = table.read_text()
            assert text.count("  set cap 8\n") == 1
            table.write_text(text.replace("  set cap 8\n", "  set cap 4\n"))
        region = target / "region"
        region.mkdir(exist_ok=True)
        for entry in (SOURCES / "phases").glob("*.vive"):
            shutil.copyfile(entry, region / entry.name)
    elif variant == "removal":
        donor, target = SOURCES / "removal", bench / "packed-lookup"
        apply(out, donor / "owned_hash_map.patch")
        for entry in donor.glob("*.vive"):
            shutil.copyfile(entry, target / entry.name)
    elif variant == "packed":
        shutil.copytree(SOURCES / "packed", bench / "btree-page-split", dirs_exist_ok=True)
    if not storage_directive:
        for file in (out / "core").rglob("*.vive"):
            body = file.read_text()
            lines = body.splitlines(keepends=True)
            if "import storage\n" in lines:
                file.write_text("".join(line for line in lines if line != "import storage\n"))
    return bench


def apply(root, patch):
    subprocess.run(["git", "apply", "--no-index", "--whitespace=nowarn", str(patch)],
                   cwd=root, check=True)
