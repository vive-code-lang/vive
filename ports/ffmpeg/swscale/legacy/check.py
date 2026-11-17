"""Exercise the public scaler's slice admission, intermediate pictures and signed planes."""
import argparse
import json
from functools import cache
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe, run


def pictures(scratch=False):
    """Run raw packed and planar scratch paths with genuinely independent pitches."""
    pairs = (
        ("rgb0", "rgba"), ("0rgb", "argb"), ("bgr0", "abgr"), ("0bgr", "bgra"),
        ("xyz12le", "rgb48be"), ("rgb48le", "xyz12be"), ("xyz12be", "xyz12le"),
        ("gray", "rgb24"), ("bgr8", "gbrp"), ("rgb4_byte", "rgba"),
    )
    for src, dst in pairs:
        if (src in {"rgb0", "0rgb", "bgr0", "0bgr", "xyz12le", "xyz12be"}) != scratch:
            continue
        for w, h, dw, dh in ((8, 8, 8, 8), (31, 18, 17, 13), (13, 12, 31, 18)):
            for si, di in ((0, 0), (15, 0), (0, 15), (5, 10)):
                for split, bottom in ((0, 0), (4, 0), (4, 1)):
                    yield src, dst, w, h, si, di, 32, split, bottom, dw, dh, 2


def picture(payload):
    traits = struct.unpack_from("=5i", payload)
    rows, error, size = struct.unpack_from("=iiQ", payload, 28)
    return traits, (rows, error), payload[44:44 + size]


def cascades(exes):
    @cache
    def full(cpu, src, dst, sw, sh, dw, dh, flip, gamma, reverse):
        argv = (cpu, src, dst, sw, sh, dw, dh, flip, sh, gamma, 2)
        return subprocess.check_output([exes[0], *map(str, argv), *(("mirror",) if reverse else ())])

    pairs = (("rgb24", "rgba"), ("gbrp", "rgba64le"), ("rgba64le", "rgba"),
             ("xyz12be", "rgb24"), ("rgb24", "xyz12le"), ("yuv420p", "rgba"),
             ("bayer_rggb8", "yuv420p"), ("bayer_bggr16le", "rgb48be"))
    counts = {2: 0, 3: 0}
    for cpu in (0, 1):
        for src, dst in pairs:
            bayer = src.startswith("bayer")
            for gamma in ((0, 1) if bayer else (1,)):
                for sw, sh, dw, dh in ((31, 24, 17, 26), (16, 16, 29, 12)):
                    for flip in (0, 5):
                        for step in (sh, 2, 4, -2, -4):
                            argv = (cpu, src, dst, sw, sh, dw, dh, flip, step, gamma, 2)
                            candidate = subprocess.check_output([exes[1], *map(str, argv)])
                            # A bottom-up separable filter operates on reversed rows.
                            # The Bayer stage must see the physical mosaic phase.
                            stock = full(cpu, src, dst, sw, sh, dw, dh, flip, gamma, step < 0 and not bayer)
                            traits, progress, pixels = picture(candidate)
                            ref_traits, _, ref_pixels = picture(stock)
                            if (traits != ref_traits or progress != (dh, 0) or pixels != ref_pixels
                                    or (step == sh and candidate != stock)):
                                raise ValueError(f"cascade pixel, status, or allocation mismatch: {argv}, "
                                                 f"stages {traits}, returned {progress}")
                            counts[traits[0]] += 1

    # The small odd-height three-stage case exposes the stale-table read
    # which can vary with allocator history in the original sliced scaler.
    for cpu in (0, 1):
        for flip in (0, 5):
            fields = (cpu, "yuv420p", "rgba", 9, 7, 16, 12, flip)
            stock = full(*fields, 1, False)
            for step in (2, 4):
                result = subprocess.check_output([exes[1], *map(str, (*fields, step, 1, 2))])
                traits, progress, pixels = picture(result)
                if progress != (12, 0) or pixels != picture(stock)[2]:
                    raise ValueError(f"odd gamma slices differed: {fields}, {step}, {progress}")
                counts[traits[0]] += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sws-legacy-") as tmp:
        builds = [(args.stock.resolve(), None), (args.vive.resolve(), args.link.resolve())]
        exes = [Path(tmp) / name for name in ("stock", "surface")]
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, args.cc, link)
        result = run(*exes, pictures, backed=True)
        result["raw_visible_frames"] = run(*exes, pictures, visible=True)["frames"]
        # The native packed converter can publish unused scratch padding after
        # synthesizing alpha/XYZ. The pixels and return value are stable.
        result["prepared_input_frames"] = run(*exes, lambda: pictures(True), visible=True)["frames"]
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, args.cc, link, HERE / "probe.c")
        admission = tuple(tuple(int(subprocess.check_output([exe, cpu, "admission"]))
                                for cpu in ("0", "1")) for exe in exes)
        if admission[0] != admission[1]:
            raise ValueError("slice admission differed")
        result["matched_invalid_calls"] = sum(admission[1])
        for cpu in ("0", "1"):
            subprocess.run([exes[1], cpu, "padding"], check=True)
        result["synthesized_alpha_padding_cases"] = 8
        result["streamed_cascades_by_stage_count"] = cascades(exes)
        print(json.dumps(result, indent=2))
