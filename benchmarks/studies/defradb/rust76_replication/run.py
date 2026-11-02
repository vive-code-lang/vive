#!/usr/bin/env python3
"""Verify complete Rust76 HTTP replication with every original and substituted writer/replica pair."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.defradb.common import check_cli
from benchmarks.studies.defradb.rust76_replication.prepare import ROLES, VIVE_PIN, prepare
from benchmarks.studies.defradb.storage import version

OPERATOR = "ports/defradb/tests/http_replication.py"
PAIRS = (("original", "original"), ("candidate", "candidate"),
         ("original", "candidate"), ("candidate", "original"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT, help="Vive Git checkout containing the public c76 source")
    parser.add_argument("--cache", type=Path, default=Path(os.getenv(
        "VIVE_RUST76_REPLICATION_CACHE", ROOT / ".research-cache/benchmarks/rust76-replication")))
    parser.add_argument("--rust-repo", type=Path, help="reuse a Git checkout of sourcenetwork/defradb.rs")
    parser.add_argument("--native-rust", type=Path, help="reuse nativeRust built at the recorded Vive revision")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cargo", default=os.environ.get("CARGO", "cargo"))
    parser.add_argument("--cargo-target", type=Path, help="reuse a dedicated Cargo target directory for both builds")
    parser.add_argument("--prepare-only", action="store_true", help="build and identify the two complete CLI programs")
    parser.add_argument("--original", type=Path, help="original Rust76 CLI to run with --candidate")
    parser.add_argument("--candidate", type=Path, help="Rust76 CLI with all five c76 substitutions")
    parser.add_argument("--out", type=Path, help="save the complete JSON result")
    args = parser.parse_args()
    if bool(args.original) != bool(args.candidate):
        parser.error("supply both --original and --candidate")
    args.cache = args.cache.resolve()
    if args.original:
        programs = {role: check_cli(getattr(args, role), role) for role in ROLES}
        info, setup = None, "supplied programs"
    else:
        programs, info, setup = prepare(args)
    result = {"study": "defradb-rust76-http-replication", "setup": setup,
              "vive_revision": VIVE_PIN, "operator": OPERATOR, "build": info,
              "programs": {role: {"bytes": path.stat().st_size, "version": version(path)}
                           for role, path in programs.items()}}
    if not args.prepare_only:
        expected = json.loads((HERE / "original.json").read_text())
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / "http_replication.py"
            source.write_bytes(subprocess.check_output(["git", "-C", args.repo, "show", f"{VIVE_PIN}:{OPERATOR}"]))
            probe = runpy.run_path(str(source))["probe"]
            observations = []
            for writer, replica in PAIRS:
                start = time.monotonic_ns()
                frame = probe(programs[writer], programs[replica])
                elapsed = time.monotonic_ns() - start
                if frame != expected:
                    raise ValueError(f"{writer} writer / {replica} replica differs from the original: {frame}")
                observations.append({"writer": writer, "replica": replica, "wall_ns": elapsed, "frame": frame})
        result.update(marker="all_four_replication_directions_verified", directions=observations)
    output = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
