"""Compare the pinned HEVC inter wrappers, their scratch buffers and the destination plane."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, link, cc):
    source = (stock / "src").resolve()
    original = (source / "libavcodec/hevc/hevcdec.c").read_text()
    weights = next(line for line in original.splitlines() if line.startswith("static const uint8_t hevc_pel_weight"))
    first = original.index("static void luma_mc_uni(")
    stop = original.index("static void hevc_await_progress(", first)
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        (directory / "stock_mc.h").write_text(weights + "\n" + original[first:stop])
        program = directory / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", source, "-I", source / "libavcodec",
                        "-I", directory, "-I", link, HERE / "check.c", link / "libvive_hevc_inter_mc.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a", "-lm", "-o", program],
                       check=True)
        subprocess.run([program], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
