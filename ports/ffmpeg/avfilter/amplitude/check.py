"""Compare registered amplitude filters with stock FFmpeg on PCM and frame boundaries."""
import argparse
from pathlib import Path
import random
import struct
import subprocess


def samples(fmt, channels):
    random_bits = random.Random(0xacf100)
    if fmt == "s32":
        words = [0, 1, 0x7fffffff, 0x80000000, 0xffffffff, 0x40000000, 0xc0000000]
        width = 4
    else:
        width = 4 if fmt == "f32" else 8
        fraction = 23 if width == 4 else 52
        sign = 1 << (width * 8 - 1)
        inf = sign - (1 << fraction)
        words = [0, sign, 1, sign | 1, inf, sign | inf, inf | (1 << (fraction - 1)) | 3, inf | 7]
    raw = bytearray()
    for n in range(185):
        for ch in range(channels):
            if n >= 165:
                bits = words[(n + ch) % len(words)]
            elif fmt == "s32":
                bits = random_bits.getrandbits(32)
            else:
                real = random_bits.uniform(-1.75, 1.75)
                packed = struct.pack("<f" if width == 4 else "<d", real)
                bits = int.from_bytes(packed, "little")
            raw.extend(bits.to_bytes(width, "little"))
    return bytes(raw)


def run(exe, fmt, channels, graph, muxer, data, *, autoconvert=True):
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_threads", "1",
                           *([] if autoconvert else ["-noauto_conversion_filters"]), "-f", fmt + "le",
                           "-ar", "8000", "-ac", str(channels), "-i", "pipe:0", "-af", graph,
                           "-c:a", "pcm_" + fmt + "le", "-f", muxer, "pipe:1"],
                          input=data, capture_output=True)


def split_frames(exe, fmt, layout, effect):
    graph = f"[0:a]aformat=sample_fmts={layout},asetnsamples=n=11:p=0,asplit[wet][dry];[wet]{effect}[out]"
    result = subprocess.run([exe, "-v", "error", "-nostdin", "-filter_complex_threads", "1",
                             "-f", fmt + "le", "-ar", "8000", "-ac", "2", "-i", "pipe:0",
                             "-filter_complex", graph, "-map", "[out]", "-map", "[dry]",
                             "-c:a", "pcm_" + fmt + "le", "-f", "framecrc", "pipe:1"],
                            input=samples(fmt, 2), capture_output=True)
    if result.returncode:
        raise ValueError(f"{graph}: {result.stderr.decode()}")
    return result.stdout


def cases():
    for shift, gain in ((0, 0), (.31, 0), (-1, 0), (.75, .1), (-.5, .05), (-.25, .25), (.2, .6)):
        yield "s32", "s32p", 10, f"dcshift=shift={shift}:limitergain={gain}:enable='not(between(n,2,4))'"
    for fmt, layout in (("f32", "flt"), ("f32", "fltp"), ("f64", "dbl"), ("f64", "dblp")):
        for contrast in (0, 33, 100):
            yield fmt, layout, 3, f"acontrast=contrast={contrast}"
    for options in ("", "=bits=2.25:mix=0:aa=0:dc=0.25", "=samples=3.25:aa=1:level_in=4:level_out=0.5",
                    "=mode=log:dc=4:bits=1:aa=0.1", "=mode=log:bits=64:mix=1:aa=1",
                    "=mode=log:bits=64:aa=0:mix=0.7:dc=0.5",
                    "=samples=2.5:lfo=1:lforange=15:lforate=199:enable='not(between(n,2,4))'",
                    "=bits=11:samples=5.25:mode=log:lfo=1:lforange=77:lforate=153"):
        yield "f64", "dbl", 2, "acrusher" + options
    yield "f64", "dbl", 2, "asendcmd=c='0.003 acrusher mode log;0.008 acrusher samples 5.5',acrusher"


def check(stock, selected, filters):
    outputs = records = 0
    for fmt, layout, channels, transform in cases():
        if not any(f in transform for f in filters):
            continue
        data = samples(fmt, channels)
        graph = f"aformat=sample_fmts={layout},asetnsamples=n=11:p=0,{transform}"
        for muxer in (fmt + "le", "framecrc"):
            runs = [run(exe, fmt, channels, graph, muxer, data) for exe in (stock, selected)]
            for result in runs:
                if result.returncode:
                    raise ValueError(f"{graph}: {result.stderr.decode()}")
            expected, actual = (r.stdout for r in runs)
            if expected != actual:
                offset = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                              min(len(expected), len(actual)))
                raise ValueError(f"{graph}, {muxer}: first difference at {offset}, "
                                 f"stock {expected[offset:offset+8].hex()}, candidate {actual[offset:offset+8].hex()}")
            if muxer == "framecrc":
                rows = sum(line.startswith(b"0,") for line in actual.splitlines())
                if rows != 17:
                    raise ValueError(f"{graph}: expected 17 frame records, got {rows}")
                records += rows
            elif len(actual) != len(data):
                raise ValueError(f"{graph}: expected {len(data)} bytes, got {len(actual)}")
            outputs += 1
    for name, fmt, layout, options in (("acontrast", "f32", "fltp", "=contrast=60"),
                                        ("dcshift", "s32", "s32p", "=shift=-0.41"),
                                        ("acrusher", "f64", "dbl", "=samples=3:mode=log")):
        if name not in filters:
            continue
        expected, actual = (split_frames(exe, fmt, layout, name + options) for exe in (stock, selected))
        rows = [line for line in actual.splitlines() if line.startswith((b"0,", b"1,"))]
        if len(rows) != 34 or actual != expected:
            raise ValueError(f"{name}: split dry and processed branches changed")
        outputs += 1
        records += len(rows)
    refusals = 0
    for f, fmt, options in (("dcshift", "s32", "=shift=2"), ("acontrast", "f32", "=enable='1'"),
                            ("acrusher", "f64", "=samples=0")):
        if f not in filters:
            continue
        results = [run(exe, fmt, 1, f + options, fmt + "le", samples(fmt, 1)) for exe in (stock, selected)]
        if results[0].returncode == 0 or results[0].returncode != results[1].returncode or any(r.stdout for r in results):
            raise ValueError(f"{f}{options}: changed refusal")
        refusals += 1
    format_refusals = 0
    for f, fmt, wrong, packed in (("dcshift", "f32", "fltp", "flt"), ("acontrast", "s32", "s32p", "s32"),
                                  ("acrusher", "f64", "dblp", "dbl")):
        if f not in filters:
            continue
        graph = f"aresample=osf={wrong},{f},aresample=osf={packed}"
        results = [run(exe, fmt, 2, graph, fmt + "le", samples(fmt, 2), autoconvert=False)
                   for exe in (stock, selected)]
        if results[0].returncode == 0 or results[0].returncode != results[1].returncode:
            raise ValueError(f"{graph}: different format negotiation")
        if any(r.stdout or b"formats" not in r.stderr for r in results):
            raise ValueError(f"{graph}: expected incompatible sample formats")
        format_refusals += 1
    print(f"{outputs} byte-identical output comparisons, {records} FRAMECRC records, "
          f"{refusals} option refusals, {format_refusals} format refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--filters", nargs="+", default=["acontrast", "dcshift", "acrusher"])
    args = p.parse_args()
    check(args.stock, args.selected, args.filters)
