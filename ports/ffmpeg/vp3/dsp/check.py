"""Run the checked reconstruction kernels against the original VP3 DSP in a pinned FFmpeg build."""
from pathlib import Path
import argparse
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from vp3.dsp.build import library


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stock", type=Path, required=True)
    ap.add_argument("--work", type=Path, required=True)
    a = ap.parse_args()
    build, work = a.stock.resolve(), a.work.resolve()
    core = HERE.parents[3] / "core"
    link = client_link(build)
    archive = library(work, core, core / ".lake/build/bin/nativeC", link[0], False)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [work / "compare", "-std=c11", "-I", build, "-I", (build / "src").resolve(),
                     "-I", work, HERE / "check.c", archive]
    subprocess.run(link, cwd=build, check=True)
    subprocess.run([work / "compare"], check=True)


if __name__ == "__main__":
    main()
