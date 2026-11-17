"""Compare residual scheduling against the original FFmpeg 8.1.1 function body."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, exports, cc, work):
    body = (stock / "src/libavcodec/h264_cavlc.c").read_text()
    luma = body.index("static av_always_inline\nint decode_luma_residual")
    entry = body.index("int ff_h264_decode_mb_cavlc(", luma)
    tail = body.index("    if(!IS_INTRA16x16(mb_type)){\n        cbp= get_ue_golomb", entry)
    # The source pin is the expectation; both schedulers call the same
    # observing coefficient reader with selectable partial failures.
    header = """#define decode_residual observed_coefficients
#define decode_luma_residual observed_luma
""" + body[luma:entry] + """static int stock_tail(const H264Context *h, H264SliceContext *sl,
                      unsigned mb_type, unsigned cbp, int dct8x8_allowed)
{
    int mb_xy = sl->mb_xy, pixel_shift = h->pixel_shift;
    int decode_chroma = CHROMA422(h) || h->ps.sps->chroma_format_idc == 1;
""" + body[tail:] + "\n#undef decode_luma_residual\n"
    (work / "stock_tail.h").write_text(header)
    src = stock / "src"
    exe = work / "cavlc-residual-check"
    subprocess.run([cc, "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", src,
                    "-I", HERE, "-I", HERE.parent, "-I", work, HERE / "probe.c",
                    exports / "libvive_avc_cavlc_residual.a", stock / "libavcodec/libavcodec.a",
                    stock / "libavutil/libavutil.a", "-lpthread", "-lm", "-lz", "-o", exe],
                   check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path, help="unmodified FFmpeg 8.1.1 H.264 build")
    cli.add_argument("exports", type=Path, help="checked residual link directory")
    cli.add_argument("--cc", default=os.getenv("CC", "cc"))
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.exports.resolve(), args.cc, Path(tmp))
