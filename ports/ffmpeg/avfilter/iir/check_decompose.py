"""Compare the linked AIIR coefficient provider with the original pinned FFmpeg source."""
import argparse
from pathlib import Path
import subprocess
import sys

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("source", type=Path, help="unpatched FFmpeg source tree")
p.add_argument("stock", type=Path, help="configured FFmpeg build containing libavutil")
p.add_argument("archive", type=Path, help="libvive_iir.a from the selected build")
p.add_argument("out", type=Path, help="scratch directory for the test executable")
p.add_argument("--cc", default="clang")
args = p.parse_args()
args.out.mkdir(parents=True, exist_ok=True)
binary = (args.out / "check-decompose").resolve()
collect = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
subprocess.run([args.cc, "-std=c17", "-O3", "-fno-math-errno", "-fno-signed-zeros",
                "-ffunction-sections", "-fdata-sections", "-fvisibility=hidden",
                "-DHAVE_AV_CONFIG_H", "-DBUILDING_avfilter", "-I", args.stock, "-I", args.source,
                Path(__file__).with_suffix(".c"), args.archive, args.stock / "libavutil/libavutil.a",
                collect, "-lm", "-pthread", "-o", binary], check=True)
subprocess.run([binary], check=True)
