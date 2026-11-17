"""Compare high-depth output callbacks selected from two libswscale builds."""
import argparse
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.registered.check import probe
from swscale.frame_checks import matching_frames, visible_pixels


def check(stock, vive, link, cc, tmp, objects=()):
    programs, frames = [], []
    for name, build, libs, extra in (("stock", stock, None, ()), ("vive", vive, link, objects)):
        program = tmp / name
        probe(build, program, cc, libs, source=HERE / "probe.c", objects=extra)
        programs.append(program)
        frame = tmp / (name + "-frames")
        probe(build, frame, cc, libs, source=HERE.parent / "context_probe.c", objects=extra)
        frames.append(frame)
    modes = {"scalar": 0, "native": 1}
    if platform.machine().lower() in {"x86_64", "amd64"}:
        modes.update(sse2=2, sse4=3)
    results = {mode: compare([subprocess.check_output([p, str(index)]) for p in programs])
               for mode, index in modes.items()}
    names = subprocess.check_output([programs[0], "--formats"], text=True).splitlines()

    def cases():
        for fmt in names:
            for src in ("yuv444p", "yuva444p16le"):
                for flags, matrix, dynamic, negative in ((4, 1, 0, 0), (8196, 5, 0, 1),
                                                        (2, 5, 1, 0), (8208, 1, 1, 1)):
                    yield src, fmt, flags, 1, matrix, dynamic, negative, 1

    accepted = refused = visible = total = 0
    for _, _, record in matching_frames(*frames, cases, accepts_refusal=lambda _: True):
        if min(struct.unpack_from("=ii", record)) < 0:
            refused += 1
        else:
            accepted += 1
            total += len(record)
            visible += len(visible_pixels(record))
    results["public"] = {"accepted_frames": accepted, "matching_refusals": refused,
                         "visible_bytes": visible, "whole_record_bytes": total}
    return results


def compare(samples):
    a, b = samples
    if len(a) != len(b):
        raise ValueError(f"callback observation bytes: stock {len(a)}, Vive {len(b)}")
    count = at = 0
    fmts = set()
    while at < len(a):
        ids = struct.unpack_from("=8I", a, at)
        if struct.unpack_from("=8I", b, at) != ids:
            raise ValueError(f"callback selection differs at {ids}")
        at += 32
        n = ids[-1]
        x, y = a[at:at+n], b[at:at+n]
        if x != y:
            off = next(i for i, (left, right) in enumerate(zip(x, y)) if left != right)
            raise ValueError(f"callback {ids[:-1]} byte {off}: stock {x[off]} Vive {y[off]}")
        fmts.add(ids[0])
        count += 1
        at += n
    return {"callback_rows": count, "pixel_formats": len(fmts), "observed_bytes": len(a)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-high-rgb-") as t:
        print(check(args.stock.resolve(), args.vive.resolve(), args.link.resolve(), args.cc, Path(t)))
