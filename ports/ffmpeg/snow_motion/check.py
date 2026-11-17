"""Compare the registered Snow prediction workers to the pinned portable implementation."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.native_probe import recipe


def check(stock, link, cc):
    source = (stock / "src").resolve()
    snow = (source / "libavcodec/snow.c").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        quarter = snow[snow.index("#define pixeltmp int16_t"):snow.index("void ff_snow_reset_contexts")]
        prediction = snow[snow.index("static void mc_block("):snow.index("#define mca(")]
        (work / "originals.h").write_text(quarter + prediction)
        obj = work / "check.o"
        subprocess.run([cc, "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", source,
                        "-I", source/"libavcodec", "-I", link, "-I", work, "-c", HERE/"check.c",
                        "-o", obj], check=True)
        cmd = [s for s in recipe(stock, "libavcodec/libavcodec.a", "ffmpeg_g")
               if not (s.startswith("fftools/") and s.endswith(".o"))]
        cmd[cmd.index("-o")+1] = work/"check"
        cmd[1:1] = [obj, link/"libvive_snow_motion.a"]
        subprocess.run(cmd, cwd=stock, check=True)
        subprocess.run([work/"check"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    check(args.stock.resolve(), args.link.resolve(), args.cc)
