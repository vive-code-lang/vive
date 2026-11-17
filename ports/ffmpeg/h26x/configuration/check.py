"""Compare registered AVC/HEVC/VVC configuration readers, their state and media output."""
import argparse
from itertools import groupby
import os
from pathlib import Path
import random
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.cbs.check import remux
from h26x.configuration.build import ROOTS
from qoi_upstream_check import link_line

SAMPLES = {
    "h264": ("h264-conformance/AUD_MW_E.264", "h264_metadata=aud=remove:sample_aspect_ratio=4/3",
             "h264-conformance-aud_mw_e", ()),
    "hevc": ("hevc-conformance/AMP_A_Samsung_4.bit", "hevc_metadata=aud=insert:sample_aspect_ratio=4/3",
             "hevc-conformance-AMP_A_Samsung_4", ("-flags", "output_corrupt")),
    "vvc": ("vvc/Hierarchical.bit", "vvc_metadata=aud=insert", "vvc-output-ref", ("-c:v", "vvc")),
}


def probe(build, directory, mode, cc):
    obj, exe = directory / (mode + ".o"), directory / mode
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [v for v in link_line(build) if not v.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def framed(units, width):
    return b"".join(len(nal).to_bytes(width, "big") + nal for nal in units)


def config(codec, width, groups, ptl=b""):
    if codec == "h264":
        sps, pps = (dict(groups).get(i, []) for i in (7, 8))
        return (bytes((1, 100, 0, 40, 0xfc | (width - 1), 0xe0 | len(sps))) + framed(sps, 2)
                + bytes((len(pps),)) + framed(pps, 2))
    vvc = codec == "vvc"
    result = bytearray((0xf8 | (width - 1) << 1 | bool(ptl),)) + ptl if vvc else bytearray(22)
    if not vvc:
        result[0], result[21] = 1, 0xfc | (width - 1)
    result.append(len(groups))
    for kind, items in groups:
        result.append(kind | 128)
        if not vvc or kind not in (12, 13):
            result += struct.pack(">H", len(items))
        result += framed(items, 2)
    return bytes(result)


def ptl(sublayers, flags, constraints, profiles):
    present = (flags >> (9 - sublayers)).bit_count() if sublayers > 1 else 0
    return (struct.pack(">HB", sublayers << 4, 0) + bytes((constraints,)) + bytes(2 + constraints) +
            (bytes((flags,)) + bytes(present) if sublayers > 1 else b"") +
            bytes((profiles,)) + bytes(4 * profiles + 6))


def histories(codec, sample):
    nals = [n for n in re.split(rb"\x00\x00+\x01", sample.read_bytes()) if len(n) > 1]
    def unit_type(nal):
        return nal[0] & 31 if codec == "h264" else (nal[0] >> 1) & 63 if codec == "hevc" else nal[1] >> 3
    params = [x for x in nals if unit_type(x) in {"h264": (7, 8), "hevc": (32, 33, 34),
                                                  "vvc": (12, 13, 14, 15, 16)}[codec]]
    groups = [(k, list(seq)[:1]) for k, seq in groupby(sorted(params, key=unit_type), unit_type)]
    if not groups:
        raise ValueError(f"no genuine parameter arrays in {sample}")
    rng = random.Random(0x265)
    frames = [(2, b""), (0, b"\x00\x00\x01" + nals[0]), (1, b""), (0, b"")]
    for width in range(1, 5):
        record = config(codec, width, groups)
        packet = framed([n for n in nals[:5] if len(n) < (1 << (8 * width))], width)
        frames.extend(((2, b""), (1, record), (0, packet)))
        for cut in range(len(record) + 1):
            frames.extend(((1, record[:cut]), (0, packet[:12])))
        for _ in range(160):
            bad = bytearray(record)
            index = rng.randrange(len(bad))
            bad[index] ^= 1 << rng.randrange(8)
            frames.append((1, bad))
        frames.extend(((1, record + b"trailing"), (1, config(codec, width, []))))
    if codec == "vvc":
        for layers in range(8):
            for flags in (0, 0xff, 0x24, 0x80):
                description = ptl(layers, flags, layers, layers % 3)
                record = config(codec, 2, groups, description)
                frames.extend((1, record[:i]) for i in range(1, 2 + len(description)))
                frames.append((1, record))
        for kind in (12, 13):
            frames.append((1, config(codec, 3, [(kind, [bytes((0, kind << 3 | 1, 0x80))])])))
    return frames


def run(stock, checked, samples, cc):
    roots = {"vive_" + r for r in ROOTS}
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        clients = [probe(build, tmp, name, cc) for name, build in (("stock", stock), ("checked", checked))]
        for codec, obj in (("h264", "cbs_h264"), ("hevc", "cbs_h265"), ("vvc", "cbs_h266")):
            names = subprocess.check_output(["nm", "-u", checked / "libavcodec" / (obj + ".o")], text=True)
            if not roots <= {s.lstrip("_") for s in names.split()}:
                raise ValueError(f"{codec} registry object is missing checked roots")
            file, bsf, fate, args = SAMPLES[codec]
            sample = samples / file
            history = histories(codec, sample)
            tape = b"".join(struct.pack(">BI", op, len(data)) + data for op, data in history)
            a, b = (subprocess.check_output([p, codec], input=tape) for p in clients)
            if not a or a != b:
                pos = next((i for i, (v, w) in enumerate(zip(a, b)) if v != w), min(len(a), len(b)))
                raise ValueError(f"{codec} state/data differs at {pos}: {a[pos:pos+60]!r} vs {b[pos:pos+60]!r}")
            plain, _ = remux(stock / "ffmpeg", codec, sample, None)
            old, new = (remux(d / "ffmpeg", codec, sample, bsf)[0] for d in (stock, checked))
            if old == plain or old != new:
                raise ValueError(f"{codec} registered metadata did not match a changed native output")
            for name, build in (("stock", stock), ("checked", checked)):
                d = tmp / ("fate-" + name) / codec
                (d / "tests/data/fate").mkdir(parents=True)
                command = shlex.join(["framecrc", *args, "-i", str(sample)])
                subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + fate, samples, "", build, command],
                               cwd=d, check=True)
                rep = d / "tests/data/fate" / (fate + ".rep")
                if rep.read_text().split(":")[:2] != [fate, "0"]:
                    raise ValueError(f"upstream {fate} reference differs")
            print(f"{codec}: {len(history)} calls, {len(a)} state/byte observations, {len(old)} metadata "
                  f"bytes and {fate} match")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
