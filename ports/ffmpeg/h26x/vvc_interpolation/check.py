"""Exercise every registered interpolation callback against the released native software DSP."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    stock, candidate = args.stock.resolve(), args.candidate.resolve()
    src = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        flags = [args.cc, "-O2", "-I", stock, "-I", src]
        original = out / "stock-dsp.o"
        subprocess.run([*flags, "-Dff_vvc_dsp_init=ff_stock_vvc_dsp_init", "-c",
                        src / "libavcodec/vvc/dsp.c", "-o", original], check=True)
        exe = out / "probe"
        subprocess.run([*flags, HERE / "check.c", original, candidate / "libavcodec/vvc/dsp.o",
                        candidate.parent / "link/libvive_vvc_interpolation.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                        "-lm", "-lz", "-pthread", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
