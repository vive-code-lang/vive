"""Compare registration order and view negotiation for every compiled capability combination."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CAPABILITIES = dict(DXVA2=1, D3D11VA=6, D3D12VA=8, VAAPI=16, VDPAU=32,
                    NVDEC=64, VIDEOTOOLBOX=128, VULKAN=256)


def check(stock, library, cc):
    source = (stock / "src").resolve()
    text = (source / "libavcodec/hevc/hevcdec.c").read_text()
    stream = text[text.index("static void export_stream_params("):text.index("static enum AVPixelFormat get_format(")]
    fmt = text[text.index("static enum AVPixelFormat get_format("):text.index("static int set_sps(")]
    # Evaluate the original configure-time alternatives as runtime conditions
    # so all 256 feature masks are checked without building 256 copies of FFmpeg.
    start = fmt.index("#define HWACCEL_MAX")
    fmt = fmt[:start] + "#define HWACCEL_MAX 9\n" + fmt[fmt.index("    enum AVPixelFormat pix_fmts", start):]
    fmt = re.sub(r"^#if CONFIG_HEVC_(\w+)_HWACCEL$",
                 lambda m: f"if (capability_mask & {CAPABILITIES[m[1]]}) {{", fmt, flags=re.M)
    fmt = fmt.replace("#endif", "}")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        (tmp / "stock_formats.inc").write_text(stream + fmt)
        exe = tmp / "negotiation"
        subprocess.run([cc, "-std=c11", "-O2", "-I", tmp, "-I", HERE, "-I", library.parent,
                        "-I", stock, "-I", source, "-I", source / "libavcodec", HERE / "negotiation.c",
                        library, stock / "libavutil/libavutil.a", "-lm", "-lpthread", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("library", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.library.resolve(), args.cc)
