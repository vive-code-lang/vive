#!/usr/bin/env python3
"""Registered R210, R10k and AVrp source and placement replays on the original FATE film."""
import argparse
import gzip
import json
import os
from pathlib import Path
import resource
import time

import film
import historical
from observe import clock, observed, profile, ratios
from owners import inspect
from row_checks import verify as verify_row
import provider as p


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", choices=("matched", "placement", "owners", "row-control"), default="matched")
    parser.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    parser.add_argument("--cache", type=Path, default=p.ROOT / ".research-cache/benchmarks/rgb10")
    parser.add_argument("--repo", type=Path, default=p.ROOT)
    parser.add_argument("--output", "--out", type=Path)
    parser.add_argument("--sample-file", type=Path)
    parser.add_argument("--official-build", type=Path)
    parser.add_argument("--git-build", type=Path)
    parser.add_argument("--origins", nargs="+", choices=("official", "git"), default=["official", "git"])
    for role in ("frozen", "public375", "before", "after"):
        parser.add_argument("--" + role + "-core", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--blocks", type=int)
    parser.add_argument("--loops", type=int)
    parser.add_argument("--seed", type=int, default=375)
    parser.add_argument("--skip-counters", action="store_true")
    parser.add_argument("--skip-owners", action="store_true")
    return parser.parse_args()


def archives(args):
    if args.study == "row-control":
        return {"stock": None, "after-compact": p.rows(args, "after", "compact"),
                **{arm: p.c_rows(args, arm) for arm in ("c-rows", "c-words", "c-fixed")}}
    if args.study != "placement":
        result = {"stock": None, "c-rows": p.c_rows(args),
                  "before-compact": p.rows(args, "before", "compact"),
                  "after-compact": p.rows(args, "after", "compact")}
        if args.study == "owners":
            result["frozen-released"] = p.rows(args, "frozen", "released")
            result["frozen-local"] = result["frozen-released"]
        return result
    result = {"stock": None, "frozen-released": p.rows(args, "frozen", "released")}
    result["frozen-local"] = result["frozen-released"]
    variants = ("direct", "compact", "helpers") if args.profile == "bounded" else (
        "direct", "pairs", "views", "compact", "helpers", "twopixels", "maps", "layout")
    for role in ("frozen", "public375"):
        for variant in variants: result[role + "-" + variant] = p.rows(args, role, variant)
    one = args.cache / "providers/public375/one-member/libvive_rgb10.a"
    if not one.is_file():
        p.replace_members(result["frozen-direct"], [result["public375-direct"].parent / "vive_rgb10_decode_row.o"], one)
    result["public375-one-member"] = one
    return result


def linked(args, specs, width, height, client):
    programs = {}
    for origin in args.origins:
        source, build = p.upstream(args, origin)
        linker = p.video.recipe(build, "ffmpeg_g", "libavcodec/libavcodec.a")
        external = p.native_adapter(args, origin, source, build)
        local = p.native_adapter(args, origin, source, build, p.local_rows(args)) if "frozen-local" in specs else None
        programs[origin] = {name: p.product(args, origin, source, build, linker,
                                           local if name == "frozen-local" else external,
                                           name, archive, client, width, height) for name, archive in specs.items()}
    return programs


def collect(args):
    started = time.monotonic()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    args.cache = args.cache.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    full = args.profile == "original"
    width, height = (640, 480) if full else (160, 120)
    planes = film.prepare(film.sample_file(args.cache, args.sample_file), width, height,
                          args.cache / "film" / args.profile)
    original = json.loads(gzip.decompress((p.HERE / "original-witnesses.json.gz").read_bytes()))
    specs = archives(args)
    all_cells = [(origin, mode, kind) for origin in args.origins for mode in ("decode", "encode") for kind in range(3)]
    checked, owners, counters = [], [], []
    row_abi = [verify_row(args, arm, archive) for arm, archive in specs.items() if archive] if args.study == "row-control" else []
    programs = linked(args, specs, width, height, "clock")
    for origin, mode, kind in all_cells:
        for arm, exe in programs[origin].items():
            checked.append(dict(origin=origin, arm=arm, mode=mode, kind=kind,
                                **observed(exe, mode, kind, planes, 1, args.cpu)))
    if args.study == "owners":
        edge = film.prepare(film.sample_file(args.cache, args.sample_file), 65, 5, args.cache / "film/65x5")
        edge_programs = linked(args, specs, 65, 5, "clock")
        for origin, mode, kind in all_cells:
            for arm, exe in edge_programs[origin].items():
                checked.append(dict(origin=origin, arm=arm, mode=mode, kind=kind, width=65, height=5,
                                    **observed(exe, mode, kind, edge, 1, args.cpu)))
    if not args.skip_owners:
        verify_specs = specs if args.study in ("owners", "row-control") else {k: v for k, v in specs.items()
            if k in ("stock", "c-rows", "before-compact", "after-compact", "frozen-released",
                     "frozen-local", "frozen-compact", "public375-compact", "public375-helpers", "public375-one-member")}
        actors = linked(args, verify_specs, width, height, "actors")
        guards = linked(args, verify_specs, width, height, "guard")
        for origin in args.origins:
            for arm in verify_specs:
                owners.append(inspect(actors[origin][arm], guards[origin][arm], original, origin, arm,
                                      full and args.study == "owners", args.cpu))
    if args.study != "owners" and not args.skip_counters:
        arms = linked(args, specs, width, height, "profile")
        for origin, mode, kind in all_cells:
            for arm, exe in arms[origin].items():
                folder = args.cache / "profiles" / args.profile / origin / arm / (mode + "-" + film.CODECS[kind])
                counters.append(dict(origin=origin, arm=arm, mode=mode, kind=kind,
                                     **profile(exe, folder, mode, kind, planes, args.cpu)))
    series = None
    if args.study != "owners":
        blocks = args.blocks if args.blocks is not None else (12 if full else 3)
        loops = args.loops or (25 if full else 5)
        if blocks and loops < 2: raise ValueError("Timing needs one warm and one measured film")
        if args.study == "placement":
            cells = [(o, "decode", 0) for o in args.origins]
            clocks = {o: {a: programs[o][a] for a in ("stock", "frozen-released", "frozen-compact", "public375-compact")}
                      for o in args.origins}
        else:
            cells, clocks = all_cells, programs
        series = clock(clocks, cells, planes, loops, blocks, args.seed, args.cpu, args.sibling)
        series["ratios"] = ratios(series)
    result = {"study": args.study, "profile": args.profile, "width": width, "height": height,
              "source_frames": 3, "cores": list(specs), "affinity": args.cpu, "sibling": args.sibling,
              "output_bytes": {k: f.stat().st_size for k, f in planes.items()},
              "checks": checked, "owners": owners, "row_abi": row_abi, "counters": counters, "clock": series,
              "elapsed_seconds": time.monotonic() - started}
    if args.study == "placement":
        result["historical_elapsed"] = historical.original_clock()
        if full: result["historical_guest_comparison"] = historical.compare(counters)
    return result


if __name__ == "__main__":
    args = arguments()
    result = collect(args)
    payload = json.dumps(result, separators=(",", ":")) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(payload)
    else:
        print(payload, end="")
