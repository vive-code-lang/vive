#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the original warm PNG inflater or all four standalone full-raster renderers."""
import argparse
from collections import Counter
import importlib.util
import json
import os
import platform
import random
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from host import host, ticks, activity, idle_enough
ROOT = HERE.parents[3]
PORT = ROOT / "ports/ffmpeg"
WINDOWS = PORT / "results/png/windows"
BASE = "dee9f233215f6cc3dc9108aa9e685c7271cca4aa"
WINDOW = "3859745a7"
GENERATOR = "2836bc7"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def git_file(revision, path, sources=None):
    if sources:
        return (sources / revision / path).read_bytes()
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{revision}:{path}"])


def primary():
    return Path(subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--path-format=absolute",
                                         "--git-common-dir"], text=True).strip()).parent


def load_module(name, source):
    spec = importlib.util.spec_from_file_location(name, source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def reference_image(args, work):
    if args.reference:
        return args.reference
    for base in (ROOT, primary()):
        cached = base / ".research-cache/ffmpeg/release-media-next/src-stock/tests/reference.pnm"
        if cached.is_file():
            return cached
    if not args.fetch_reference:
        raise SystemExit("Pass --reference /path/to/FFmpeg-n8.1.1/tests/reference.pnm or --fetch-reference.")
    out = work / "reference.pnm"
    subprocess.run(["curl", "-fLsS", f"https://raw.githubusercontent.com/FFmpeg/FFmpeg/{FFMPEG}/tests/reference.pnm",
                    "-o", out], check=True)
    return out


def inflate(args, work):
    sys.path[:0] = [str(PORT / "upstream"), str(PORT)]
    from qoi_timing import pixels
    from png_check import scanlines
    reference = reference_image(args, work)
    exe = work / "inflate"
    subprocess.run([args.cc, "-O3", "-std=c11", HERE / "png_inflate.c", "-lz", "-o", exe], check=True)
    cases = []
    for content in ("repeating-rgba", "noisy-reference"):
        rgba = pixels(512, 384, content, reference)
        pixels_by_row = [[rgba[j:j+4] for j in range(i, i+2048, 4)] for i in range(0, len(rgba), 2048)]
        raw, kinds = scanlines(pixels_by_row, 6, 8, 0, 0)
        data = work / (content + ".raw")
        packet = work / (content + ".idat")
        data.write_bytes(raw)
        packet.write_bytes(zlib.compress(raw))
        attempts = []
        while True:
            start_ticks = ticks(args.siblings)
            lines = subprocess.check_output([exe, packet, data, str(args.rounds)], text=True).splitlines()
            busy = activity(start_ticks, ticks(args.siblings))
            accepted = idle_enough(busy, args.sibling_idle_floor)
            attempts.append({"accepted":accepted,"siblings":busy,"elapsed_ns":[int(line.split()[2]) for line in lines[1:]]})
            if accepted or not args.rounds:
                break
            if len(attempts)>8:
                raise RuntimeError("sibling remained busy during warm PNG inflate")
        _, version, compressed, filtered, rows, allocations = lines[0].split()
        cases.append({"content": content, "zlib": version, "idat_bytes": int(compressed),
                      "filtered_bytes": int(filtered), "rows": int(rows), "warm_replays": 12,
                      "warm_allocations": int(allocations), "row_filter_counts": dict(sorted(Counter(kinds).items())),
                      "elapsed_ns": [int(line.split()[2]) for line in lines[1:]], "attempts":attempts})
    return {"boundary": "Resident zlib inflate using Z_PARTIAL_FLUSH and a 2049-byte reusable row. "
            "inflateReset, input generation, stream creation and byte verification precede each measured interval.",
            "cases": cases}


def raster(args, work):
    core = args.core or next((p for p in (ROOT / "core", primary() / "core")
                              if (p / ".lake/build/bin/nativeC").is_file()), ROOT / "core")
    native = args.native_c or core / ".lake/build/bin/nativeC"
    if not native.is_file():
        raise SystemExit("Build core/nativeC with lake or pass --native-c and --core.")
    sources = work / "sources"
    sources.mkdir(exist_ok=True)
    for name in ("png_check.py", "reference.py"):
        (sources / name).write_bytes(git_file(GENERATOR, "ports/ffmpeg/" + name,args.sources))
    sys.path.insert(0, str(sources))
    import png_check
    load_module("raster_replay", WINDOWS / "replay.py").raster_inputs(png_check, work)
    compiler_uses_storage = "import storage" in (core / "std/byte_io.vive").read_text().splitlines()
    names = {"base": "vive_png_base", "limit": "vive_png_limit", "offset": "vive_png_offset_real",
             "window": "vive_png_window_real"}
    objects = []
    for arm, symbol in names.items():
        tree = sources / arm
        port = tree / "ports/ffmpeg"
        port.mkdir(parents=True, exist_ok=True)
        rev = WINDOW if arm == "window" else BASE
        for filename in ("png.vive", "png_file_raster.vive", "png_file.c", "png_file.h"):
            (port / filename).write_bytes(git_file(rev, "ports/ffmpeg/" + filename,args.sources))
        if arm in ("limit", "offset"):
            subprocess.run(["patch", "--silent", "-p1", "-i", WINDOWS / (arm + "-control.patch")], cwd=tree, check=True)
        if not compiler_uses_storage:
            f = port / "png.vive"
            f.write_text(f.read_text().removeprefix("import storage\n"))
        emitted = work / (arm + ".c")
        with emitted.open("wb") as out:
            subprocess.run([native, "export", port / "png_file_raster.vive", "png_file_render", symbol], stdout=out, check=True)
        obj = work / (arm + ".o")
        subprocess.run([args.cc, "-O3", "-std=c11", "-I", core / "runtime", "-c", emitted, "-o", obj], check=True)
        objects.append(obj)
    # Keep the original timed call, checks, eight timed shapes and two link orders.
    # Only the two trial counts change for the short receiver.
    harness = (WINDOWS / "raster.c").read_text()
    counts = {"unsigned reps = w == 512 ? 3 : 64;": f"unsigned reps = {args.calls};",
              "block < 24": f"block < {args.rounds}",
              "(block/2) % 4": f"((block/2) + {random.Random(args.seed).randrange(4)}) % 4"}
    for original, replacement in counts.items():
        if harness.count(original) != 1:
            raise ValueError("the archived raster harness has a different repetition loop")
        harness = harness.replace(original, replacement)
    (work / "raster.c").write_text(harness)
    bridge = work / "bridge.o"
    subprocess.run([args.cc, "-O3", "-std=c11", "-c", WINDOWS / "raster-bridge.c", "-o", bridge], check=True)
    observations, groups = [], []
    for order, ordered in (("forward", [*objects, bridge]), ("reverse", [bridge, *reversed(objects)])):
        exe = work / order
        subprocess.run([args.cc, "-O3", "-std=c11", work / "raster.c", *ordered, core / "runtime/runtime.c", "-o", exe], check=True)
        check = subprocess.check_output([exe, "check"], cwd=work, text=True).strip()
        if "20 PNG raster shapes matched" not in check:
            raise ValueError(check)
        if args.rounds:
            attempts=0
            while True:
                start_ticks=ticks(args.siblings)
                lines=subprocess.check_output([exe],cwd=work,text=True).splitlines()
                busy=activity(start_ticks,ticks(args.siblings))
                accepted=idle_enough(busy,args.sibling_idle_floor)
                groups.append({"link_order":order,"attempt":attempts,"siblings":busy,"accepted":accepted,
                               "rows":len(lines),"rejected_rows":lines if not accepted else []})
                if accepted:
                    break
                attempts+=1
                if attempts>8:
                    raise RuntimeError("sibling remained busy during resident PNG raster")
            for line in lines:
                width, height, channels, adam, block, arm, calls, elapsed = line.split("\t")
                observations.append({"link_order": order, "width": int(width), "height": int(height),
                    "channels": int(channels), "adam7": bool(int(adam)), "block": int(block), "arm": arm,
                    "calls": int(calls), "elapsed_ns": int(elapsed)})
    return {"boundary": "Resident checked PNG pass geometry, filters and scatter on prefiltered RGB/RGBA frames. "
            "Fixture creation, zlib, source generation, allocation, validation and process startup are outside the native timer.",
            "source_base": BASE, "source_window": WINDOW, "fixture_source": GENERATOR, "native_c": str(native),
            "verified_shapes_per_link_order": 20, "observations": observations, "groups":groups}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", choices=("inflate", "raster", "command", "command-build", "stage"))
    p.add_argument("--rounds", type=int, default=2, help="zero runs correctness and allocation checks only")
    p.add_argument("--calls", type=int, default=1, help="native raster calls per arm and block")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--core", type=Path)
    p.add_argument("--native-c", type=Path)
    p.add_argument("--sources", type=Path, help="portable Git snapshots produced by the stage profile")
    p.add_argument("--seed", type=int, default=20261102)
    p.add_argument("--sibling-idle-floor", type=float, default=.90)
    p.add_argument("--programs",type=Path,default=Path(os.environ.get("VIVE_VIDEO_PNG_PROGRAMS","/tmp/vive-video-products/png-programs")),help="standalone CLI build cache")
    p.add_argument("--stock",type=Path,help="pinned FFmpeg n8.1.1 stock executable")
    p.add_argument("--fate",type=Path,help="n8.1.1 tests/data/images containing png/01.png")
    p.add_argument("--published-cli",type=Path,help="archived standalone executable built by the original issuer")
    p.add_argument("--previous-native-c",type=Path,help="build the original application with this predecessor compiler")
    p.add_argument("--previous-core",type=Path,help="runtime source tree matching the predecessor compiler")
    p.add_argument("--reference", type=Path)
    p.add_argument("--fetch-reference", action="store_true")
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--cpu", type=int)
    args = p.parse_args()
    if args.rounds < 0 or args.calls < 1:
        p.error("rounds must be nonnegative and calls must be positive")
    if args.profile=="stage":
        if not args.sources:
            p.error("stage requires --sources DIR")
        for revision,names in ((BASE,("png.vive","png_file_raster.vive","png_file.c","png_file.h")),
                               (WINDOW,("png.vive","png_file_raster.vive","png_file.c","png_file.h")),
                               (GENERATOR,("png_check.py","reference.py"))):
            for name in names:
                path="ports/ffmpeg/"+name
                dest=args.sources/revision/path
                dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(git_file(revision,path))
        from png_command import stage
        stage(ROOT,BASE,WINDOW,GENERATOR,args.sources,git_file)
        return
    metadata=host(args.cpu,args.cc);args.siblings=metadata.get("siblings",[])
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-png-stage-") as temp:
        work = (args.artifacts or Path(temp)).resolve()
        work.mkdir(parents=True, exist_ok=True)
        started=time.perf_counter_ns()
        if args.profile.startswith("command"):
            from png_command import command
            record=command(args,work,(ROOT,BASE,WINDOW,GENERATOR,WINDOWS,git_file))
        elif args.profile=="raster":
            record=raster(args,work)
            record["warm_raster_ns"]=sum(r["elapsed_ns"] for r in record["observations"])
        else:
            record=inflate(args,work)
            record["warm_inflate_ns"]=sum(sum(r["elapsed_ns"]) for r in record["cases"])
        record.update({"profile": args.profile, "host": platform.node(), "architecture": platform.machine(),
                       "rounds": args.rounds, "cpu": args.cpu,"seed":args.seed,"host_metadata":metadata,
                       "receiver_wall_ns":time.perf_counter_ns()-started})
        report = json.dumps(record, indent=2) + "\n"
        (work / "report.json").write_text(report)
        print(report, end="")


if __name__ == "__main__":
    main()
