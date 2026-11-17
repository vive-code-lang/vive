"""Compare entire allocations with aliased YUYV/UYVY source and destination planes."""
import argparse
from contextlib import ExitStack
import json
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.frame_checks import record
from swscale.registered.check import probe, replacement_object


def cases():
    shapes = [(2, 2), (6, 3), (14, 2), (16, 4), (18, 5), (30, 4), (32, 5),
                     (34, 4), (48, 4), (64, 2), (96, 3), (128, 4), (130, 5)]
    machine = platform.machine()
    if machine in ("riscv64", "loongarch64"):
        shapes.extend((width, 4) for width in (1, 3, 15, 31, 33, 63, 65, 129))
    elif machine in ("arm64", "aarch64"):
        shapes.extend((width, 4) for width in (33, 63, 65, 129))
    for kind in range(4):
        for w, h in shapes:
            for overlap in range(8):
                for signs in (0, 1, 2, 7):
                    yield kind, w, h, overlap, signs


def compare(stock, checked, cpus=("scalar", "native")):
    counts, errors = {}, {}
    for cpu in cpus:
        total = 0
        with ExitStack() as stack:
            pair = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in (stock, checked)]
            try:
                for case in cases():
                    a, b = (record(proc, case) for proc in pair)
                    if a != b and (cpu, case[0]) not in errors:
                        at = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
                        errors[cpu, case[0]] = case, at
                    total += 1
            finally:
                for proc in pair:
                    proc.stdin.close()
            for proc in pair:
                if proc.wait():
                    raise RuntimeError(f"{proc.args} exited {proc.returncode}")
        counts[cpu] = total
    if errors:
        raise ValueError(f"first differing byte by CPU/input family: {errors}")
    return counts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    with TemporaryDirectory(prefix="vive-yuv-ordered-") as tmp:
        pair = []
        for name, build, link in (("stock", a.stock, None), ("vive", a.vive, a.link)):
            exe = Path(tmp) / name
            probe(build.resolve(), exe, a.cc, link, source=HERE / "ordered_probe.c")
            pair.append(exe)
        cpus = ["scalar", "native"]
        if platform.machine() in ("x86_64", "AMD64"):
            cpus += ["mmx", "sse2", "avx2"]
        counts = compare(*pair, cpus)
        failed = Path(tmp) / "noalloc"
        obj = replacement_object(a.vive.resolve(), "libswscale/rgb2rgb", Path(tmp) / "rgb2rgb.o",
                                 flags=("-Dav_malloc=ff_vive_unpack_deny_alloc",))
        probe(a.vive.resolve(), failed, a.cc, a.link, source=HERE / "ordered_probe.c",
              cflags=("-DVIVE_UNPACK_DENY_ALLOC",), objects=(obj,))
        counts["refused_shared_allocation"] = compare(pair[0], failed)
        print(json.dumps(counts, indent=2))
