"""Compare the fast 16.16 scaler, including wraparound and the documented padding boundary."""
import argparse
from collections import Counter
from contextlib import ExitStack
import platform
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.frame_checks import matching_frames, record
from swscale.registered.check import probe


def segmented_rows(stock, vive, link, cc, directory):
    if "#define HAVE_MMXEXT_INLINE 1" not in (vive / "config.h").read_text().splitlines():
        return 0
    programs = []
    for tag, build, libs in (("stock", stock, None), ("vive", vive, link)):
        binary = Path(directory) / ("segmented-" + tag)
        probe(build, binary, cc, libs, HERE / "segmented_rows.c")
        programs.append(binary)
    count = 0
    for src, dst in ((16, 32), (64, 96), (320, 1088), (32752, 65536), (32768, 65536),
                     (32768, 65568), (32784, 65568), (65536, 131072)):
        for padding, backing in ((16, 0), (16, 1), (17, 1), (31, 1), (128, 1)):
            shape = list(map(str, (src, dst, padding, backing)))
            expected = subprocess.check_output([programs[0], *shape, "1"])
            actual = subprocess.check_output([programs[1], *shape, "0"])
            if expected != actual:
                i = next(i for i, (a, b) in enumerate(zip(expected, actual)) if a != b)
                raise ValueError(f"segmented {shape}, word {i // 2}: {expected[i]} != {actual[i]}")
            count += 1
    return count


def cases():
    for src, dst in (("gray", "gray"), ("yuv420p", "yuv420p"), ("yuv444p", "yuv444p")):
        for w, out in ((1, 13), (7, 19), (8, 1), (8, 9), (17, 32), (65, 19), (16,32), (32,96),
                       (48,64), (48,160), (64,224), (272,288), (4096,8192),
                       (32767, 32773), (32768, 65536), (32769, 65538),
                       (65535, 65537), (65536, 65539), (65537, 65543)):
            h = 5 if w < 100 else 1
            for dynamic, reverse in ((0, 0), (0, 1), (1, 0)):
                yield src, dst, w, h, out, h, 1, 0, dynamic, 0, reverse


def callback_rows(stock, vive):
    tested = 0
    witness = {}
    for w, out in ((1, 1), (1, 17), (2, 33), (7, 19), (8, 9), (17, 32), (65, 19),
                   (32767, 65534), (32768, 65536), (32769, 65538),
                   (65535, 131070), (65536, 131072), (65537, 131074)):
        inc = (w * 65536 + out // 2) // out
        for padding in (0, 255):
            args = list(map(str, (w, out, inc, padding)))
            expected = subprocess.check_output([stock, *args])
            result = subprocess.check_output([vive, *args])
            if result != expected:
                at = next(i for i, v in enumerate(result) if v != expected[i])
                raise ValueError(f"luma/chroma callback mismatch at byte {at} for {args}")
            if w == 32769:
                witness[padding] = expected
            tested += 1
    if witness[0] == witness[255]:
        raise ValueError("the signed-boundary case did not observe its documented padding")
    return tested


def vsx_rows(stock, vive):
    shapes = ((1, 17), (2, 33), (7, 16), (8, 9), (9, 20), (15, 31), (16, 32), (18, 38),
              (33, 65), (71, 87), (256, 517), (32767, 32780), (32768, 65536),
              (32769, 65538), (65536, 65539))
    count = 0
    with ExitStack() as stack:
        pair = [stack.enter_context(subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                for exe in (stock, vive)]
        try:
            for source, width in shapes:
                for inc in (0, (source * 65536 + width // 2) // width):
                    for seed in (0, 1):
                        case = source, width, inc, seed
                        expected, actual = (record(proc, case) for proc in pair)
                        if expected != actual:
                            off = next(i for i, x in enumerate(expected) if x != actual[i])
                            raise ValueError(f"VSX luma/chroma differs at byte {off} for {case}")
                        count += 1
        finally:
            for proc in pair:
                proc.stdin.close()
        for proc in pair:
            if proc.wait():
                raise ValueError(f"{proc.args} exited {proc.returncode}")
    return count

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    a = parser.parse_args()
    with TemporaryDirectory(prefix="vive-fast-bilinear-") as directory:
        programs = {}
        for name, source in (("resize", HERE.parent / "resize_probe.c"), ("rows", HERE / "rows.c")):
            pair = []
            for which, build, link in (("stock", a.stock, None), ("vive", a.vive, a.link)):
                exe = Path(directory) / (which + "-" + name)
                probe(build.resolve(), exe, a.cc, link, source=source)
                pair.append(exe)
            programs[name] = pair
        counts = Counter()
        for _, shape, _ in matching_frames(*programs["resize"], cases):
            counts["sws_scale_frame" if shape[8] else "sws_scale"] += 1
        counts["callback_cases"] = callback_rows(*programs["rows"])
        if platform.machine() in ("ppc64le", "powerpc64le"):
            workers = []
            for name, build, link in (("stock", a.stock, None), ("vive", a.vive, a.link)):
                exe = Path(directory) / (name + "-vsx")
                probe(build.resolve(), exe, a.cc, link, source=HERE / "vsx_probe.c")
                workers.append(exe)
            counts["vsx_callback_cases"] = vsx_rows(*workers)
        counts["segmented_callback_cases"] = segmented_rows(a.stock, a.vive, a.link, a.cc, directory)
        guard = [subprocess.run([exe, "guard"]).returncode for exe in programs["rows"]]
        if guard != [77, 0]:
            raise ValueError(f"protected edge expected a stock padding fault and exact Vive output, got {guard}")
        print(json.dumps({"cpu": ["scalar", "native"], **counts,
                          "guard_page": {"stock": "read beyond 16-byte padding", "vive": "constant output"}}, indent=2))
