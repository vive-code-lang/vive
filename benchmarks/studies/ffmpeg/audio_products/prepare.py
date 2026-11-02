#!/usr/bin/env python3
"""Prepare the registered disc, SMPTE 302M and D-Cinema FFmpeg products."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from prepare import source_revision, stage_snapshot, stage as stage_shared

PORTS = HERE / "ports"
INVENTORY = json.loads((PORTS / "inventory.json").read_text())
ISSUERS = json.loads((PORTS / "pcm-issuers.json").read_text())
REORDER = json.loads((PORTS / "disc-reorder.json").read_text())
ARMS = {
    "disc": [("disc-owned", "stock", "stock", None), ("disc-owned", "vive", "owned", "issuer-f88"),
             ("disc-reorder", "vive", "reordered", "issuer-disc-reorder"), ("disc-owned", "vive", "vive", "public")],
    "s302m": [("s302m-owned", "stock", "stock", None), ("s302m-owned", "vive", "owned", "issuer-s302m"),
              ("s302m-owned", "vive", "vive", "public")],
    "daud": [("daud-selected", "stock", "stock", None), ("daud-previous", "vive", "previous", "daud"),
             ("daud-selected", "vive", "vive", "daud")],
}
BUILDERS = {"disc": "disc/owned/build.py", "s302m": "s302m/owned/build.py", "daud": "codec/build.py"}


def stage(repo, cache, profile):
    if profile == "issuer-f88":
        return stage_shared(repo, cache / "sources", profile)
    if profile in INVENTORY["profiles"]:
        return stage_snapshot(repo, cache / "sources", profile, INVENTORY["base"], INVENTORY["profiles"][profile],
                              PORTS / (profile + ".patch"))
    record = REORDER if profile == "disc-reorder" else ISSUERS[profile]
    parent = stage(repo, cache, record["base_profile"])
    target = cache / "sources" / profile
    if (target / "revision").is_file():
        return target
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        tree = Path(temp) / "source"
        shutil.copytree(parent, tree, ignore=shutil.ignore_patterns(".lake"))
        subprocess.run(["git", "apply", "--whitespace=nowarn", PORTS/(profile+".patch")], cwd=tree, check=True,
                       env=dict(os.environ, GIT_CEILING_DIRECTORIES=temp))
        (tree/"revision").write_text(record["revision"]+"\n")
        tree.rename(target)
    return target


def current_dialect(source, cache, profile):
    dest = cache / "public-syntax" / profile
    shutil.copytree(source, dest, dirs_exist_ok=True)
    for file in dest.rglob("*.vive"):
        lines = file.read_text().splitlines(keepends=True)
        if any(line.strip() == "import storage" for line in lines):
            file.write_text("".join(line for line in lines if line.strip() != "import storage"))
    return dest


def build(study, profile, arm, role, issuer, source, args):
    if issuer in (None, "public"):
        core = args.core
    elif issuer == "daud":
        core = args.daud_core
    else:
        core = stage(args.repo, args.cache, issuer)/"core"
        if not (core/".lake/build/bin/nativeC").is_file():
            subprocess.run(["lake", "build", "nativeC"], cwd=core, check=True)
    if issuer == "public" and not args.original_syntax:
        source = current_dialect(source, args.cache, profile)
    dest = args.cache / "build" / (profile + "-" + role)
    dest.mkdir(parents=True, exist_ok=True)
    cmd = [sys.executable, source / "ports/ffmpeg/pcm" / BUILDERS[study], arm,
           "--archive", args.archive, "--out", dest, "--cc", args.cc, "-j", str(args.jobs)]
    if arm == "vive":
        if study == "daud":
            cmd += ["--native", core / ".lake/build/bin/nativeC", "--runtime", core / "runtime"]
        else:
            cmd += ["--core", core]
    start = time.monotonic_ns()
    with (dest / (arm + ".log")).open("w") as log:
        subprocess.run(cmd, check=True, stdout=log, stderr=subprocess.STDOUT)
    elapsed = time.monotonic_ns() - start
    link = args.cache / "products" / study / role
    link.parent.mkdir(parents=True, exist_ok=True)
    if not link.exists():
        link.symlink_to(dest / arm, target_is_directory=True)
    return {"study": study, "role": role, "port": (source / "revision").read_text().strip(),
            "issuer": source_revision(core) if arm == "vive" else None, "build_wall_ns": elapsed,
            "executable_bytes": (link / "ffmpeg").stat().st_size, "command": list(map(str, cmd))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("studies", nargs="+", choices=ARMS)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--archive", type=Path, help="FFmpeg n8.1.1 release source archive")
    parser.add_argument("--core", type=Path, default=ROOT / "core", help="built public Core for the owned products")
    parser.add_argument("--daud-core", type=Path, help="built historical 67502b058 Core")
    parser.add_argument("--original-syntax", action="store_true", help="use the original storage directive with an older issuer")
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    if not args.sources_only and (not args.archive or ("daud" in args.studies and not args.daud_core)):
        parser.error("building requires --archive and the D-Cinema study requires --daud-core")
    for key in ("cache", "repo", "archive", "core", "daud_core"):
        path = getattr(args, key)
        if path:
            setattr(args, key, path.resolve())
    for study in args.studies:
        receipts = []
        for profile, arm, role, issuer in ARMS[study]:
            source = stage(args.repo, args.cache, profile)
            if issuer and issuer.startswith("issuer-"):
                stage(args.repo, args.cache, issuer)
            if not args.sources_only:
                receipts.append(build(study, profile, arm, role, issuer, source, args))
        if receipts:
            (args.cache / "products" / study / "build.json").write_text(json.dumps(receipts, indent=2) + "\n")


if __name__ == "__main__":
    main()
