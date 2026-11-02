#!/usr/bin/env python3
"""Rebuild FFmpeg's AV1 OBU callback with grouped out parameters and native value returns."""
import argparse
import gzip
import json
import os
from pathlib import Path
import tempfile

from issuers import DEFAULT, HERE, PINS, compiler_root
from av1 import media, products


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="measure all four marked regions with bounded inputs")
    p.add_argument("--events", choices=("build", "headers", "registered", "cli", "instructions", "time", "all"), default="all")
    p.add_argument("--original", action="store_true", help="use all original streams, histories, clock denominators and routes")
    p.add_argument("--issuers", type=Path, default=DEFAULT)
    p.add_argument("--base-source", type=Path, help="public Core base source for preparing the historical compilers")
    p.add_argument("--application", type=Path)
    p.add_argument("--caller", type=Path, help="AV1 port from the public caller pin in pins.json")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-value-header")
    p.add_argument("--build", type=Path, help="directory for reusable compiled programs")
    p.add_argument("--sdk", action="append", default=[], metavar="ORIGIN/PROFILE=DIR",
                   help="use a configured FFmpeg 8.1.1 source build instead of building this SDK")
    p.add_argument("--context", action="append", choices=products.CONTEXTS, help="run only a selected original SDK")
    p.add_argument("--dvd-prefix", type=Path, help="built libdvdread 6.1.3/libdvdnav 6.1.1 prefix")
    p.add_argument("--media", type=Path, help="directory with the five original FATE streams (.ivf or .mp4)")
    p.add_argument("--archive", type=Path, help="FFmpeg n8.1.1 Git source tarball")
    p.add_argument("--official-archive", type=Path, help="FFmpeg 8.1.1 release tarball")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--seed", type=int, default=20261102)
    p.add_argument("--blocks", type=int, help="accepted time blocks per cohort (original default six)")
    p.add_argument("--cpu", type=int)
    p.add_argument("--sibling", type=int, help="parked SMT sibling for the original elapsed admission")
    p.add_argument("--out", type=Path, help="write the JSON receipt to this path")
    args = p.parse_args()
    args.contexts = tuple(args.context or products.CONTEXTS)
    args.sdks = {key: Path(value).resolve() for key, value in (row.split("=", 1) for row in args.sdk)}
    args.tools = {"official-archive": args.official_archive} if args.official_archive else {}
    args.cache = args.cache.resolve()
    args.archive = args.archive or args.cache / "n8.1.1.tar.gz"
    args.build = (args.build or args.cache / "products").resolve()
    actual_issuer = compiler_root(args.issuers, args.base_source)
    if actual_issuer != args.issuers:
        args.issuers = actual_issuer
        args.build = args.build / "source-reissues" / "native-value"
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    manifest = args.build / "build.json"
    if args.events == "build" or not manifest.exists():
        built = products.build(args)
    else:
        built = json.loads(manifest.read_text())
    result = {"study": "ffmpeg-av1-value-return", "original": args.original, "pins": PINS,
              "seed": args.seed, "contexts": args.contexts, "build": built}
    if args.events != "build":
        from av1 import grade, measured
        valid, malformed = media.prepare(args)
        with gzip.open(HERE / "history/av1-observations.json.gz", "rt") as archive:
            historical = json.load(archive)
        if args.events in ("headers", "all"):
            result["headers"] = grade.headers(args, valid)
            if args.original and result["headers"] != historical["headers"]:
                raise ValueError("direct header counts differ from the original upstream oracle")
        for event in ("registered", "cli"):
            if args.events in (event, "all"):
                result[event] = grade.processes(args, valid, malformed, event, built["frozen"], historical[event])
        if args.events in ("instructions", "time", "all"):
            result.update(measured.observe(args, valid, built["frozen"], historical["instructions"]))
    body = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(body)
    else:
        print(body, end="")


if __name__ == "__main__":
    main()
