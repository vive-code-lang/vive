"""Compare every coefficient token and the complete parser state with the pinned FFmpeg source."""
from pathlib import Path
import argparse
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from vp3.tokens.build import library


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("upstream", "stock", "work"):
        p.add_argument("--" + name, required=True, type=Path)
    a = p.parse_args()
    build, upstream, work = a.stock.resolve(), a.upstream.resolve(), a.work.resolve()
    link = client_link(build)
    core = HERE.parents[3] / "core"
    archive = library(work, core, core / ".lake/build/bin/nativeC", link[0], False)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [work / "compare", "-std=c11", "-DHAVE_AV_CONFIG_H", "-O2", "-ffunction-sections", "-fdata-sections",
                     "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections",
                     "-I", build, "-I", upstream, "-I", work,
                     f'-DVP3_ORIGINAL_SOURCE="{upstream / "libavcodec/vp3.c"}"', HERE / "check.c", archive]
    subprocess.run(link, cwd=build, check=True)
    subprocess.run([work / "compare"], check=True)


if __name__ == "__main__":
    main()
