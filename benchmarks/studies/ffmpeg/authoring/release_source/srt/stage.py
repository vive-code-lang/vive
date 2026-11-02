#!/usr/bin/env python3
"""Restore the exact SRT compiler inputs from the public PCM issuer and release sources."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from recount import ROOT, Sources


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--issuer-only", action="store_true", help="stage the original compiler and runtime without the SRT workload")
    args = p.parse_args()
    pin = json.loads((HERE / "issuer.json").read_text())
    target = args.output.resolve()
    target.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        base = scratch / "base"
        subprocess.run([sys.executable, HERE.parents[2] / "pcm_codecs/issuers/stage.py",
            "--repo", args.repo, "--output", base, pin["parent"][:9]], check=True)
        donor = base / pin["parent"][:9]
        for name in pin["files"]:
            dest = target / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(donor / name, dest)
        subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "e216a76f8.patch"],
                       cwd=target, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(target.parent)), check=True)
        if not args.issuer_only:
            manifest = json.loads((HERE.parent / "inventory.json").read_text())
            sources = Sources(manifest["sources"], args.repo, None, scratch)
            for name in pin["port_files"]:
                dest = target / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text(sources.text(pin["port_revision"] + ":" + name))
    (target / "revision").write_text(pin["revision"] + "\n")


if __name__ == "__main__":
    main()
