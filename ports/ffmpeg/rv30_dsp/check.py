"""Exercise the installed stock and Surface RV30 interpolation tables with identical pixels."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, candidate, link, cc):
    source = (candidate / "src").resolve()
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        objects = []
        for unit in ("rv30dsp", "h264chroma"):
            obj = directory / (unit + ".o")
            subprocess.run([cc, "-O2", "-DHAVE_AV_CONFIG_H", "-I", candidate, "-I", source,
                            "-I", source / "libavcodec", "-I", link,
                            "-Dff_rv30dsp_init=checked_rv30dsp_init",
                            "-Dff_h264chroma_init=checked_h264chroma_init",
                            "-c", source / "libavcodec" / (unit + ".c"), "-o", obj], check=True)
            objects.append(obj)
        exe = directory / "check"
        subprocess.run([cc, "-O2", "-I", stock, "-I", stock / "src", Path(__file__).with_suffix(".c"),
                        *objects, link / "libvive_rv30_dsp.a", link / "libvive_h264_mc_chroma.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a", "-lm",
                        "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.link.resolve(), args.cc)
