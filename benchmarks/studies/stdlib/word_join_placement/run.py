#!/usr/bin/env python3
"""Time the original allocating word join in two linked placements against the prior, Clang++ and Rust."""
import argparse
import json
from pathlib import Path
import tempfile

from products import HERE, build, verify
from clock import measure, regrade
from instructions import profile
from model import SHAPES


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--edition", choices=("initial", "dedicated", "frozen", "single-word-separator"), default="dedicated")
    p.add_argument("--events", choices=("time", "build", "check", "instructions", "regrade"), default="time")
    p.add_argument("--original", action="store_true", help="seven original shapes, eight paired blocks and 175 ms child CPU target")
    p.add_argument("--case", action="append", choices=SHAPES, help="isolate a particular row distribution")
    p.add_argument("--sources", type=Path, help="prepared public trees named by eight-character revision")
    p.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE", help="prepared previous, initial or dedicated issuer")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-word-join-placement")
    p.add_argument("--build", type=Path)
    p.add_argument("--out", type=Path, help="result directory; fresh child and pair records are written here")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--cpu", type=int)
    p.add_argument("--sibling", type=int)
    p.add_argument("--seed", type=int, default=105013)
    p.add_argument("--blocks", type=int, help="override the accepted blocks per comparison cell")
    p.add_argument("--target-ms", type=int, help="override the whole-child CPU calibration target")
    args = p.parse_args()
    args.issuers = {role: Path(path).resolve() for role, path in (pair.split("=", 1) for pair in args.issuer)}
    args.cache = args.cache.resolve()
    args.build = (args.build or args.cache / "products" / args.edition).resolve()
    args.out = (args.out or args.cache / "results" / args.edition).resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.events == "regrade":
        result = {"study": "stdlib-word-join-placement", "historical": regrade(HERE / "original-observations.json.gz")}
    else:
        manifest = args.build / "build.json"
        if args.events == "build" or not manifest.exists():
            built = build(args)
            manifest.write_text(json.dumps(built, indent=2) + "\n")
        else:
            built = json.loads(manifest.read_text())
        result = {"study": "stdlib-word-join-placement", "edition": args.edition, "original_shapes": args.original,
                  "build": built}
        if args.events == "time":
            result["time"] = measure(args, built)
        elif args.events == "instructions":
            result["instructions"] = profile(args, built)
        elif args.events == "check":
            result["checks"] = {role: {layout: verify(p["executable"], args.case or SHAPES,
                                                        ("original" if args.original else "bounded",))
                                       for layout, p in variants.items()}
                                for role, variants in built["products"].items()}
    destination = args.out / "result.json"
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(destination)


if __name__ == "__main__":
    main()
