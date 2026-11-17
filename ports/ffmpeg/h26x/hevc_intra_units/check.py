"""Compare the registered HEVC PU workers with the pinned stock helpers."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    source = (stock / "src").resolve()
    original = (source / "libavcodec/hevc/hevcdec.c").read_text()
    first = original.index("static int luma_intra_pred_mode(")
    middle = original.index("static av_always_inline void set_ct_depth(", first)
    chroma = original.index("static const uint8_t tab_mode_idx[]", middle)
    stop = original.index("static int hls_coding_unit(", chroma)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "stock_units.h").write_text(original[first:middle] + original[chroma:stop])
        program = work / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", source, "-I", source / "libavcodec",
                        "-I", work, "-I", link, HERE / "check.c", link / "libvive_hevc_intra_units.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                        "-lm", "-o", program], check=True)
        subprocess.run([program], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
