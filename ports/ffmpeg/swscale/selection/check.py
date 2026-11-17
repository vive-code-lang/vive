"""Compare actual registered callback identities and alignment for every admitted pixel-format pair."""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe, replacement_object, run


def observer(build, link, exe, work, cc, grouped):
    unit = "libswscale/swscale_unscaled"
    source = work / "observed.c"
    source.write_text((build / "src" / (unit + ".c")).read_text() + '\n#include "oracle.h"\n')
    obj = replacement_object(build, unit, work / "observed.o", source, ("-I", str(HERE), f"-DVIVE_TEST_COMPONENT_GROUP={int(grouped)}"))
    probe(build, exe, cc, link, HERE / "probe.c", objects=(obj,))


def policies(exes):
    counts = Counter()
    for cpu in ("0", "1"):
        expected, actual = (subprocess.check_output([exe, cpu]) for exe in exes)
        if len(expected) != len(actual):
            raise ValueError(f"format enumeration differed: CPU {cpu}, {len(expected)}, {len(actual)}")
        for left, right in zip(struct.iter_unpack("=5H", expected), struct.iter_unpack("=5H", actual)):
            if left != right:
                raise ValueError(f"CPU {cpu}, source/dest/policy/route/alignment: stock {left}, Surface {right}")
            counts["observations"] += 1
            counts["installed"] += int(right[3] > 1)
    return counts


def cases():
    pairs = (("gbrp", "rgba"), ("rgb24", "gbrap"), ("gbrp10le", "gbrap10le"),
             ("rgba64be", "gbrp12le"), ("x2rgb10le", "gbrp12le"), ("yuv444p12le", "yuv444p12be"),
             ("yuv420p", "nv12"), ("nv24", "yuv420p"), ("rgb24", "rgb565le"),
             ("yuyv422", "yuv422p"), ("bgr8", "gbrp"), ("bayer_bggr8", "rgb24"))
    for sf, df in pairs:
        for w, h in ((8, 8), (18 if sf == "yuyv422" else 17, 12), (32, 16)):
            # The native YUYV reader uses U pitch for V; its own guarded
            # provider suite covers independent V storage.
            for si, di in (((0, 0),) if sf == "yuyv422" else ((0, 0), (5, 10))):
                for flags in (1, 2, 16, 262146):
                    yield sf, df, w, h, si, di, 32, 0, 0, w, h, flags


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"): p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    with TemporaryDirectory(prefix="sws-selection-") as directory:
        work = Path(directory)
        builds = [(a.stock.resolve(), None), (a.vive.resolve(), a.link.resolve())]
        exes = [work / n for n in ("stock", "surface")]
        grouped = "#define CONFIG_LIBVIVE_SWSCALE 1" in (a.vive / "config.h").read_text().splitlines()
        for exe, (build, link) in zip(exes, builds):
            observer(build, link, exe, work, a.cc, grouped)
        choices = policies(exes)
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, a.cc, link)
        print(json.dumps({**run(*exes, cases, backed=True), **choices}, indent=2))
