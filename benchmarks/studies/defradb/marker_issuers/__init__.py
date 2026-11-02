"""Reissue the original Core providers for the captured DefraDB wire studies."""
import json
import subprocess
from pathlib import Path

from benchmarks.build import build_compiler
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from benchmarks.toolchain_sources import issuer_lock


HERE = Path(__file__).resolve().parent
SOURCES = json.loads((HERE / "sources.json").read_bytes())


def source(repo, cache, role):
    record = SOURCES[role]
    revision = record["revision"]
    names = subprocess.check_output(
        ["git", "-C", repo, "ls-tree", "-r", "--name-only", record["base"], "--", "core"],
        text=True,
    ).splitlines()
    roots = {"Vive", "runtime", "std"}
    files = []
    for name in names:
        parts = Path(name).parts[1:]
        if parts[0] in roots or (len(parts) == 1 and (
            parts[0] == "lean-toolchain" or parts[0].endswith((".lean", ".toml", ".json"))
        )):
            files.append(name)
    issuers = cache / "issuers"
    with issuer_lock(issuers / revision):
        source = stage_snapshot(repo, issuers, revision, record["base"],
                                {**record, "files": files}, with_ffmpeg=False,
                                patches=[HERE / name for name in record["patches"]])
    return source / "core"


def compiler(repo, cache, role, lake):
    core = source(repo, cache, role)
    return build_compiler(core, lake, immutable=True), core / "runtime"
