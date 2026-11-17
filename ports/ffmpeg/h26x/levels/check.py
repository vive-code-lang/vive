"""Compare AVC/HEVC descriptor selection and the registered metadata filters with FFmpeg."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def run(stock, candidate, samples):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk",
                    "LEVELS_STOCK_SRC=" + str((stock / "src").resolve()), "h26x-levels-client"],
                   cwd=candidate, check=True)
    subprocess.run([candidate / "h26x-levels-client"], check=True)
    for build in (stock, candidate):
        subprocess.run(["make", "fate-h264-levels", "fate-h265-levels"], cwd=build, check=True)
    for codec, stream in (("h264", "h264/bbc2.sample.h264"), ("hevc", "hevc-conformance/CONFWIN_A_Sony_1.bit")):
        args = ["-v", "error", "-f", codec, "-i", samples / stream, "-an", "-c:v", "copy",
                "-bsf:v", codec + "_metadata=level=auto", "-f", codec, "pipe:1"]
        a, b = (subprocess.check_output([build / "ffmpeg", *args]) for build in (stock, candidate))
        if a != b or not a:
            raise AssertionError(f"{codec} metadata filter returned different bytes")
        print(f"{codec} level=auto matched all {len(a)} packet bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "candidate", "samples"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    run(args.stock.resolve(), args.candidate.resolve(), args.samples.resolve())
