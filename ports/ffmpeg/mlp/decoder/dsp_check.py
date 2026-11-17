"""Compare the checked MLP DSP workers with the pinned stock libavcodec's runtime dispatch."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
ROOTS = ("mlp_filter", "mlp_rematrix", "mlp_pack")


def check(stock, native, cc):
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        names = [arg for root in ROOTS for arg in (root, "vive_" + root)]
        subprocess.run([native, "export-many", HERE / "dsp.vive", tmp, *names], check=True)
        executable = tmp / "mlp-dsp-check"
        libraries = [stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a"]
        for name in ("avcodec", "avutil"):
            libraries.extend(shlex.split(config["EXTRALIBS-" + name]))
        sources = [tmp / ("vive_" + root + ".c") for root in ROOTS]
        subprocess.run([cc, "-std=c11", "-O2", "-I", CORE / "runtime", "-I", stock,
                        "-I", (stock / "src").resolve(), HERE / "dsp_check.c", *sources,
                        *libraries, "-o", executable], check=True)
        subprocess.run([executable], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="the configured pinned stock FFmpeg build")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    check(args.stock.resolve(), args.native_c.resolve(), args.cc)
