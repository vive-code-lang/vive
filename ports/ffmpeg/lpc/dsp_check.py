"""Compare the two actual LPCContext DSP callbacks on caller-supplied padded buffers."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def observe(build, executable):
    src = (build / "src").resolve()
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    cppflags = shlex.split(config["CPPFLAGS"].replace("$(SRC_PATH)", str(src)))
    extras = shlex.split(config["EXTRALIBS-avcodec"]) + shlex.split(config["EXTRALIBS-avutil"])
    subprocess.run([*shlex.split(config["CC"]), *cppflags, *shlex.split(config["CFLAGS"]),
                    "-I", build, "-I", src, HERE / "dsp_observe.c",
                    build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                    *shlex.split(config["LDFLAGS"]), *extras, "-o", executable], check=True)
    return subprocess.check_output([executable]).splitlines()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True, help="stock FFmpeg build directory")
    cli.add_argument("--candidate", type=Path, required=True, help="checked FFmpeg build directory")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as work:
        expected = observe(args.stock.resolve(), Path(work) / "stock")
        actual = observe(args.candidate.resolve(), Path(work) / "candidate")
    if expected != actual:
        for stock, checked in zip(expected, actual):
            if stock != checked:
                raise ValueError((stock.decode(), checked.decode()))
        raise ValueError(("observation counts", len(expected), len(actual)))
    print(f"{len(expected)} padded and unaligned DSP values and floating flags matched")
