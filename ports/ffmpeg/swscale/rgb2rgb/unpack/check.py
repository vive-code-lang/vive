"""Compare complete public sws_scale allocations for packed YUYV/UYVY input."""
import platform
import subprocess
import sys
from contextlib import ExitStack
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from frame_checks import record
from registered.check import run
from rgb2rgb.edge_checks import main


def cases():
    for source in ("yuyv422", "uyvy422"):
        for dest in ("yuv420p", "yuva420p", "yuv422p"):
            # Cross the eight-pair MMX rounding boundary and the 32-pixel
            # NEON rewind boundary. Keep the final 4:2:0 slice at least two
            # lines long to exercise the defined upstream pair loop.
            for w, h in ((2, 2), (14, 3), (16, 4), (18, 5), (30, 6), (32, 7),
                         (34, 8), (64, 4), (130, 6), (33, 5), (63, 6)):
                padding_values = (0, 16) if not w % 2 or source != "uyvy422" or dest != "yuv422p" else (256,)
                for pad in padding_values:
                    for si, di in ((0, 0), (1, 15), (0, 6)):
                        slices = [(0, 0)]
                        if h >= 4:
                            slices.append((2, 0))
                            if not h % 2:
                                slices.append((2, 1))
                        for split, bottom in slices:
                            yield source, dest, w, h, si, di, pad, split, bottom, w, h, 4


def repaired_cases(machine):
    if machine in ("arm64", "aarch64"):
        for source in ("yuyv422", "uyvy422"):
            for dest in ("yuv420p", "yuv422p"):
                for width in (1, 7, 17, 31):
                    yield source, dest, width, 4, 0, 0, 0, 0, 0, width, 4, 4
            for width in (2, 18, 32, 65):
                yield source, "yuv420p", width, 1, 0, 0, 0, 0, 0, width, 1, 4
    elif machine in ("x86_64", "AMD64"):
        for width in (1, 17, 33, 129):
            yield "uyvy422", "yuv422p", width, 4, 0, 0, 0, 0, 0, width, 4, 4


def verify(stock, vive):
    result = run(stock, vive, cases, backed=True)
    def raw_cases():
        for case in cases():
            source, dest, width = case[:3]
            if platform.machine() not in ("x86_64", "AMD64") or not (
                    source == "uyvy422" and dest == "yuv422p" and width & 1):
                yield case
    result["raw_frames"] = run(stock, vive, raw_cases)["frames"]
    # Stock's scalar reader is the reference for geometries where a native
    # counter underflows or its vector tail crosses an unpadded plane.
    with ExitStack() as stack:
        pair = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                for exe, cpu in ((stock, "0"), (vive, "1"))]
        fixed = 0
        try:
            for case in repaired_cases(platform.machine()):
                if record(pair[0], case) != record(pair[1], case):
                    raise ValueError(f"bounded native output differs from scalar for {case}")
                fixed += 1
        finally:
            for p in pair:
                p.stdin.close()
        for p in pair:
            if p.wait():
                raise RuntimeError(f"{p.args} exited {p.returncode}")
    result["bounded_native_frames_against_scalar"] = fixed
    return result


if __name__ == "__main__":
    main(__doc__, "uyvy", verify)
