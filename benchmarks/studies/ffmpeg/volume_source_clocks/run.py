#!/usr/bin/env python3
"""Replay the resident fixed-volume source and gain treatments with paired stock controls."""
import argparse
import csv
from functools import cache
import io
import itertools
import json
from pathlib import Path
import platform
import random
from statistics import median, quantiles
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from products import DATA, ROOT, options, prepare
sys.path.insert(0, str(ROOT / "ports/ffmpeg"))
from fixtures import bench_input
from volume_check import api

FOLDER = "ports/ffmpeg/results/mac-volume-"
SCOPE = {"loop": "original", "map": "map", "signed": "signed", "controls": "controls"}
SHAPES = tuple(itertools.product(("s16", "s16p"), (160, 4096), (0, 1)))


@cache
def git_text(repo, revision, path):
    return subprocess.check_output(["git", "-C", repo, "show", revision + ":" + path], text=True)


def treatments(args):
    cases = json.loads(git_text(args.repo, DATA["original_commands"]["controls"], FOLDER + "controls/cases.json"))
    name = SCOPE[args.scope]
    if name != "controls":
        cases = [c for c in cases if c["raw_file"].startswith("../mac-volume-" + name + "/")]
    if args.treatment:
        cases = [c for c in cases if c["case"] in args.treatment]
    elif name == "controls" and not (args.all or args.archived_only or args.list):
        cases = [c for c in cases if c["case"] in ("mapped-signed-iso-disjoint-q384",
                                                   "mapped-unsigned-fortified-copy-q65536")]
    return cases


def tables(repo, name, file):
    text = git_text(repo, DATA["original_commands"][name], FOLDER + name + "/" + file + ".tsv")
    return list(csv.DictReader(io.StringIO(text), delimiter="\t"))


def grade(rows):
    groups = {}
    for r in rows:
        key = (r["case"], r["format"], int(r["packet_samples"]), int(r["shared"]), int(r["gain_q8"]))
        groups.setdefault(key, {}).setdefault(int(r["block"]), {})[r["implementation"]] = r
    result = []
    for (case, fmt, size, shared, gain), blocks in groups.items():
        pairs = list(blocks.values())
        speeds = {arm: median(1000 * int(p[arm]["scalar_samples"]) / int(p[arm]["ns"]) for p in pairs)
                  for arm in ("stock", "vive")}
        q1, mid, q3 = quantiles([int(p["vive"]["ns"]) / int(p["stock"]["ns"]) for p in pairs],
                                n=4, method="inclusive")
        result.append({"case": case, "format": fmt, "channels": 2, "packet_samples": size,
                       "shared": shared, "gain_q8": gain, "stock_Msamples_s": speeds["stock"],
                       "vive_Msamples_s": speeds["vive"], "paired_vive_over_stock_ns": mid, "p25": q1, "p75": q3})
    return result


def archived(args, cases):
    result = []
    for c in cases:
        src = "controls" if c["raw_file"] == "timings.tsv" else c["raw_file"].split("/")[1].removeprefix("mac-volume-")
        rows = tables(args.repo, src, "timings")
        sample = [dict(r, case=c["case"]) for r in rows
                  if int(r["gain_q8"]) == c["gain_q8"] and r.get("case", c["case"]) == c["case"]]
        if len(sample) != 192:
            raise ValueError((c["case"], "expected eight shapes, 12 pairs each", len(sample)))
        result.extend(sample)
    cells = grade(result)
    reference = tables(args.repo, SCOPE[args.scope], "summary")
    for c in cells:
        matching = next(r for r in reference if r.get("case", c["case"]) == c["case"] and r["format"] == c["format"]
                        and int(r["packet_samples"]) == c["packet_samples"] and int(r["shared"]) == c["shared"]
                        and int(r.get("gain_q8", c["gain_q8"])) == c["gain_q8"])
        for k in ("stock_Msamples_s", "vive_Msamples_s", "paired_vive_over_stock_ns", "p25", "p75"):
            if round(c[k], 3) != float(matching[k]):
                raise ValueError((c["case"], k, c[k], matching[k]))
    return {"archived": True, "samples": result, "cells": cells}


def expected_pcm(data, gain):
    samples = struct.unpack("<" + str(len(data) // 2) + "h", data)
    return struct.pack("<" + str(len(samples)) + "h",
                       *(max(-32768, min(32767, (word * gain + 128) >> 8)) for word in samples))


def observed(program, fmt, size, shared, gain, source, dest, expected, mode):
    child = subprocess.run([program, fmt, "2", str(size), str(gain), str(shared), "0", source, dest],
                           capture_output=True, text=True, check=True)
    line = next(l for l in child.stderr.splitlines() if l.startswith("VOLUME_CALLS "))
    inplace, disjoint, accepted, refused, length = map(int, line.split()[1:])
    planes = 2 if fmt == "s16p" else 1
    calls = len(expected) // (4 * size) * planes
    copy_calls = calls if shared and mode == "disjoint" else 0
    if (inplace, disjoint, accepted, refused, length) != (calls - copy_calls, copy_calls, calls, 0, len(expected)):
        raise ValueError((fmt, size, shared, line))
    if dest.read_bytes() != expected:
        raise ValueError((fmt, size, shared, "registered output disagrees with signed PCM oracle"))
    return {"inplace_calls": inplace, "disjoint_calls": disjoint, "accepted": accepted, "refused": refused,
            "output_bytes": length}


def run(args, cases, work):
    frames = 327680 if args.all else 20480
    blocks = args.blocks or (12 if args.all else 2)
    cycles = 4
    shapes = SHAPES if args.all else (("s16", 4096, 1), ("s16p", 160, 0))
    if args.shape:
        shapes = [s for s in SHAPES if "-".join(map(str, s)) in args.shape]
    stock, products = prepare(args, dict.fromkeys(c["case"].rsplit("-q", 1)[0] for c in cases))
    work.mkdir(parents=True, exist_ok=True)
    data = bench_input("s16le", frames * 2)
    source = work / "input.pcm"
    source.write_bytes(data)
    samples, checks = [], []
    for c in cases:
        gain, name = c["gain_q8"], c["case"]
        prod = products[name.rsplit("-q", 1)[0]]
        outputs = {"stock": stock, "vive": prod["binary"]}
        expected = expected_pcm(data, gain)
        for fmt, size, shared in shapes:
            for arm, image in outputs.items():
                dest = work / (arm + "-gate.pcm")
                api(image, fmt, 2, size, shared, gain, 0, source, dest)
                if dest.read_bytes() != expected:
                    raise ValueError((name, fmt, size, shared, arm, "complete PCM mismatch"))
            obs = observed(prod["observed"], fmt, size, shared, gain, source, work / "observed-gate.pcm",
                           expected, prod["adapter"])
            checks.append(dict(case=name, format=fmt, packet_samples=size, shared=shared, **obs))
        if args.check_only:
            continue
        rng = random.Random(811)
        for block in range(blocks):
            order = list(shapes)
            rng.shuffle(order)
            for fmt, size, shared in order:
                shape = (fmt, size, shared)
                arms = list(outputs)
                if (block + shapes.index(shape)) % 2:
                    arms.reverse()
                for position, arm in enumerate(arms, 1):
                    ns, packets, count = api(outputs[arm], fmt, 2, size, shared, gain, cycles, source)
                    samples.append(dict(case=name, block=block, order=position, format=fmt, channels=2,
                                        packet_samples=size, shared=shared, gain_q8=gain, implementation=arm,
                                        ns=ns, frames=packets, scalar_samples=count))
    return {"archived": False, "platform": platform.platform(), "clock": "resident AVFilter send/receive",
            "blocks": blocks, "cycles": cycles, "stereo_frames_per_cycle": frames, "products": products,
            "checks": checks, "samples": samples, "cells": grade(samples)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scope", choices=SCOPE)
    options(p)
    p.add_argument("--treatment", action="append")
    p.add_argument("--shape", action="append", choices=["-".join(map(str, s)) for s in SHAPES], help="format-packet_samples-shared, e.g. s16-4096-1")
    p.add_argument("--all", action="store_true", help="327,680 original stereo frames and all 12 paired blocks")
    p.add_argument("--blocks", type=int, choices=range(2, 25, 2))
    p.add_argument("--archived-only", action="store_true")
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--list", action="store_true")
    p.add_argument("--records", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    cases = treatments(args)
    if args.list:
        print("\n".join(c["case"] for c in cases))
        return
    if not cases:
        p.error("the selected scope has no matching treatment")
    if args.archived_only:
        result = archived(args, cases)
    else:
        with tempfile.TemporaryDirectory(prefix="vive-volume-") as tmp:
            result = run(args, cases, args.records or Path(tmp))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{args.scope}: {len(cases)} source/gain treatments, {len(result['cells'])} paired cells, "
          f"{len(result['samples'])} child observations")


if __name__ == "__main__":
    main()
