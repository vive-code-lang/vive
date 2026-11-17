"""Compare both XYZ/RGB callbacks and public scaled frames against FFmpeg 8.1.1."""
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.registered.check import probe, run


def cases():
    for big in ("le", "be"):
        xyz = "xyz12" + big
        for rgb in ("rgb48" + big, "rgb48" + ("be" if big == "le" else "le"), "rgb24", "yuv420p"):
            for src, dst in ((xyz, rgb), (rgb, xyz)):
                for w, h, dw, dh in ((7, 6, 7, 6), (9, 8, 13, 10)):
                    for split, bottom in ((0, 0), (4, 0), (4, 1)):
                        for si, di in ((0, 1), (1, 0)):
                            yield (src, dst, w, h, si, di, 64, split, bottom, dw, dh, 4)


def check(stock, vive, link, cc, work, objects=()):
    callbacks, frames = [], []
    for label, build, archives, objs in (("stock", stock, None, ()), ("vive", vive, link, objects)):
        a, b = work / (label + "-rows"), work / (label + "-frames")
        probe(build, a, cc, archives, source=HERE / "probe.c", objects=objs)
        probe(build, b, cc, archives, objects=objs)
        callbacks.append(a)
        frames.append(b)
    header = struct.Struct("=6I")
    stride = header.size + 1536
    n = 0
    for cpu in ("0", "1"):
        a, b = (subprocess.check_output([exe, cpu]) for exe in callbacks)
        if len(a) != len(b) or len(a) % stride: raise ValueError("incomplete callback output")
        if a != b:
            at = next(i for i in range(len(a)) if a[i] != b[i])
            row, byte = divmod(at, stride)
            raise ValueError(f"CPU {cpu}, big/reverse/width/height/layout/signs "
                             f"{header.unpack_from(a, row * stride)}, byte {byte - header.size}: {a[at]} != {b[at]}")
        n += len(a) // stride
    return {"callback_invocations": n, "public": run(*frames, cases, backed=True)}
