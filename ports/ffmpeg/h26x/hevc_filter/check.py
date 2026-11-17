"""Compare in-loop filter callbacks using the stock FFmpeg DSP table."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, library, cc, vvc):
    source = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as temp:
        for stem in (("check_sao",) if vvc else ("check_sao", "check_deblock")):
            exe = Path(temp) / stem
            options = ["-DVIVE_CHECK_VVC_SAO", "-I", HERE.parent / "vvc_sao"] if vvc else []
            subprocess.run([cc, "-O2", "-I", stock, "-I", source, "-I", source / "libavcodec",
                            "-I", HERE, *options, HERE / (stem + ".c"), library,
                            stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                            "-pthread", "-lm", "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock H.265 or H.266 build")
    parser.add_argument("library", type=Path, help="libvive_hevc_dsp.a containing the shared SAO workers")
    parser.add_argument("--vvc", action="store_true", help="compare the VVC DSP callbacks and block sizes")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock, args.library, args.cc, args.vvc)
