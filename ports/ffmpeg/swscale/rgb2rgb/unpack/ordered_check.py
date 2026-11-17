"""Compare entire allocations with aliased YUYV/UYVY source and destination planes."""
import argparse
from contextlib import ExitStack
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.frame_checks import record
from swscale.registered.check import probe


def cases():
    for kind in range(4):
        for w, h in ((2, 2), (6, 3), (14, 2), (16, 4), (18, 5), (30, 4), (32, 5),
                     (34, 4), (48, 4), (64, 2), (96, 3), (128, 4), (130, 5)):
            for overlap in range(8):
                for signs in (0, 1, 2, 7):
                    yield kind, w, h, overlap, signs


def compare(stock, checked):
    counts, errors = {}, {}
    for cpu in ("scalar", "native"):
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
        print(json.dumps(compare(*pair), indent=2))
