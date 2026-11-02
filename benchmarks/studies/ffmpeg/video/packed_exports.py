#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Rebuild the six compiler controls retained alongside the packed-row products."""
import argparse
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from packed_build import COHORT, FINAL, ROOT, sizes


RELEASE_PARENT = "fd05c7283371be8517069ae27eac08c61c495a6d"
SURFACE = "ports/defradb/surface/doc_stream_action.vive"
SOURCES = ["surface/compiler", "surface/vive", SURFACE,
           "ports/ffmpeg/h264_idct_blocks.vive", "ports/defradb/doc_index_key/key.vive"]
ISSUER = ["core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/FrontendMain.lean",
          "core/HostOwnMain.lean", "core/RustHostMain.lean", "core/lakefile.toml",
          "core/lake-manifest.json", "core/lean-toolchain", "core/runtime", "core/std"]


def snapshot(revision, paths, destination):
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", ROOT, "archive", revision, *paths], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-x", "-C", destination], stdin=archive, check=True)


def stage_sources(directory):
    snapshot(FINAL, SOURCES, directory)
    original = subprocess.check_output(["git", "-C", ROOT, "show",
                                        f"{COHORT}:core/bench/packed-lanes/results/products.json"])
    (directory / "products.json").write_bytes(original)


def issuer(cache, revision, supplied, lake):
    if supplied:
        return supplied.resolve()
    path = cache / "issuers" / revision
    if not (path / "core/.lake/build/bin/nativeC").is_file():
        snapshot(revision, ISSUER, path)
        subprocess.run([lake, "build", "nativeC"], cwd=path / "core", check=True)
    return path / "core"


def qualify(args, sources):
    original = json.loads((sources / "products.json").read_text())
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    stream = cache / "stream.vive"
    subprocess.run([sys.executable, sources / "surface/vive", "emit-core-export", sources / SURFACE,
                    "--entry", "doc_stream_action", "--output", stream], check=True)
    core_bytes = stream.stat().st_size
    if core_bytes != original["current_surface_bytes"]:
        raise ValueError("typed stream lowering differs from the retained Core-source size")
    issuers = {"parent": issuer(cache, RELEASE_PARENT, args.parent, args.lake),
               "candidate": issuer(cache, FINAL, args.final, args.lake)}
    compilers = {"clang-18": args.clang, "gcc-13": args.gcc}
    records = []
    for item in original["current_ports"]:
        entry, symbol = item["entry"], item["symbol"]
        source = stream if item["source"] == "stream.vive" else sources / item["source"]
        row = {"source": item["source"], "entry": entry, "symbol": symbol, "arms": {}}
        artifacts = {}
        for role, compiler in issuers.items():
            output = cache / role / entry
            output.mkdir(parents=True, exist_ok=True)
            unit = output / (symbol + ".c")
            with unit.open("wb") as file:
                subprocess.run([compiler / ".lake/build/bin/nativeC", "export", source, entry, symbol],
                               stdout=file, check=True)
            files = {"C": unit}
            objects = {}
            for name, cc in compilers.items():
                obj = output / (name + ".o")
                subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-I", compiler / "runtime",
                                "-c", unit, "-o", obj], check=True)
                files[name] = obj
                objects[name] = sizes(obj)
            artifacts[role] = files
            measured = {name: file.stat().st_size for name, file in files.items()}
            archived = item["arms"][role]
            row["arms"][role] = {"file_bytes": measured, "object_sections": objects,
                                 "archived_file_bytes": archived,
                                 "matches_archived_size": {k: v == archived[k] for k, v in measured.items()}}
        row["identical_parent_candidate"] = {
            name: file.read_bytes() == artifacts["candidate"][name].read_bytes()
            for name, file in artifacts["parent"].items()
        }
        if not all(row["identical_parent_candidate"].values()):
            raise ValueError(f"release-parent and final artifacts differ for {entry}")
        records.append(row)
    return {"source_revisions": {"inputs": FINAL, "release_parent": RELEASE_PARENT, "final": FINAL,
                                 "original_receipt": COHORT},
            "host": platform.platform(),
            "compilers": {name: subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
                          for name, cc in compilers.items()},
            "flags": ["-std=c11", "-O2", "-fPIC"],
            "typed_stream": {"surface_source": SURFACE, "surface_source_bytes": (sources / SURFACE).stat().st_size,
                             "generated_core_bytes": core_bytes,
                             "archived_current_surface_bytes": original["current_surface_bytes"]},
            "current_ports": records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--sources", type=Path, help="prepared public inputs for a worker without Git history")
    parser.add_argument("--stage-sources", action="store_true")
    parser.add_argument("--parent", type=Path, help="built fd05c728 Core directory")
    parser.add_argument("--final", type=Path, help="built 2aac4550c Core directory")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--clang", default="clang-18")
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    sources = (args.sources or args.cache / "sources").resolve()
    if args.stage_sources or not (sources / "products.json").is_file():
        stage_sources(sources)
    if args.stage_sources:
        return
    data = json.dumps(qualify(args, sources), indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
