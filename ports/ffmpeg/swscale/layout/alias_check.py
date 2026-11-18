"""Compare packed, planar and semiplanar word transfers when public plane windows alias."""
import argparse
import itertools
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe


def cases():
    packed = ("rgb48le", "bgr48be", "rgba64be", "bgra64le")
    planar = ("gbrp9le", "gbrp10be", "gbrap12le", "gbrp14be", "gbrap16be")
    tens = ("x2rgb10le", "x2bgr10le")
    pairs = [*itertools.product(packed, planar), *itertools.product(planar, packed),
             *itertools.product(tens, planar[1:]), *itertools.product(planar[1:], tens)]
    yuv = ("yuv420p", "yuva420p", "yuv420p10le", "yuv420p12le", "yuv420p16le")
    pairs.extend(itertools.product(yuv, ("p010le", "p016le")))
    for src, dst in pairs:
        for w, h in ((7, 4), (17, 7)):
            for layout in (0, 1, 2, 3, 4, 5, 6, 7, 8):
                for flip in (0, 5, 10):
                    yield src, dst, w, h, layout, flip


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    cells = list(cases())
    request = "".join(" ".join(map(str, cell)) + "\n" for cell in cells).encode()
    with TemporaryDirectory(prefix="sws-layout-alias-") as work:
        controls = []
        for label, build, link in (("stock", a.stock, None), ("vive", a.vive, a.link)):
            exe = Path(work) / label
            probe(build, exe, a.cc, link, source=HERE.parent / "registered/alias_probe.c")
            controls.append(exe)
        for cpu in ("0", "1"):
            with TemporaryFile() as ref, TemporaryFile() as got:
                for exe, file in zip(controls, (ref, got)):
                    subprocess.run([exe, cpu, "cases"], input=request, stdout=file, check=True)
                    file.seek(0)
                for cell in cells:
                    expected, actual = ref.read(16388), got.read(16388)
                    if len(expected) != 16388 or len(actual) != 16388:
                        raise ValueError(f"short allocation for {cell}")
                    if expected != actual:
                        diff = next(i for i, (x, y) in enumerate(zip(expected, actual)) if x != y)
                        raise ValueError(f"CPU {cpu}, {cell}: byte {diff}, "
                                         f"stock {expected[diff]}, checked {actual[diff]}")
            print(f"CPU {cpu}: {len(cells)} identical full public allocations", flush=True)


if __name__ == "__main__":
    main()
