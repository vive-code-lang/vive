"""Compare checked physical-tail refills with FFmpeg's cached unchecked GetBitContext."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def check(stock, native, cc):
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        ops = ("take", "peek", "skip")
        names = [name for op in ops for name in ("ff_msb_" + op, "vive_test_" + op)]
        subprocess.run([native, "export-many", HERE.parent / "msb_state.vive", out, *names], check=True)
        exe = out / "refill"
        subprocess.run([cc, "-O2", "-DCACHED_BITSTREAM_READER=1", "-DUNCHECKED_BITSTREAM_READER=1",
                        "-I", CORE / "runtime", "-I", HERE.parent, "-I", stock, "-I", stock / "src",
                        HERE / "msb_refill.c", *(out / ("vive_test_" + op + ".c") for op in ops),
                        stock / "libavutil/libavutil.a", "-lpthread", "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    check(args.stock.resolve(), args.native.resolve(), args.cc)
