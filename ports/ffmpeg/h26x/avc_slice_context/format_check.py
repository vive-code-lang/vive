"""Exercise AVC format negotiation for every build-time device set, plus crop geometry."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DEVICES = dict(DXVA2=1, D3D11VA=6, D3D12VA=8, VAAPI=16, VDPAU=32,
               NVDEC=64, VIDEOTOOLBOX=128, VULKAN=256)


def check(stock, archive, makefile):
    original = (stock / "src/libavcodec/h264_slice.c").read_text()
    fmt = original.split("static enum AVPixelFormat get_pixel_format(H264Context", 1)[1]
    fmt, rest = fmt.split("/* export coded and cropped frame dimensions", 1)
    # Turn the pinned build-time device choices into a test input without
    # changing any condition on bit depth, sampling, color range, or order.
    fmt = fmt[fmt.index("    enum AVPixelFormat pix_fmts"):].replace("[HWACCEL_MAX + 2]", "[11]")
    fmt = re.sub(r"^#if CONFIG_H264_(\w+)_HWACCEL$",
                 lambda m: f"if (caps & {DEVICES[m[1]]}) {{", fmt, flags=re.M)
    fmt = fmt.replace("#endif", "}")
    fmt = "static enum AVPixelFormat stock_format(H264Context *h, int force_callback, unsigned caps)\n{\n" + fmt
    dims = rest[rest.index("static void init_dimensions"):rest.index("static int h264_slice_header_init")]
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "avc_slice_format_check.c"
        driver = (HERE / "format_check.c").read_text()
        path.write_text(driver.replace('/* PINNED_WORKERS */', fmt + dims.replace("init_dimensions", "stock_dimensions", 1)))
        subprocess.run(["make", "-s", "-C", stock, "-f", "Makefile", "-f", makefile,
                        "avc-slice-format-check", "CHECK_OUT=avc-slice-format-check",
                        "CHECK_SOURCE=" + str(path), "CHECK_LIB=" + str(archive)], check=True)
        subprocess.run([stock / "avc-slice-format-check"], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("archive", type=Path)
    p.add_argument("--makefile", type=Path, default=HERE.parent / "service_check.mk")
    args = p.parse_args()
    check(args.stock.resolve(), args.archive.resolve(), args.makefile.resolve())
