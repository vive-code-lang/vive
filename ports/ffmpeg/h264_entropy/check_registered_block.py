"""Compare decoder state, destinations and diagnostics with pinned FFmpeg's CAVLC leaf."""
import argparse
from pathlib import Path
import subprocess

import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from stock_check import dry_command


def check(stock, native_archive, output):
    source = (stock / "src").resolve()
    exe = output / "registered-block-check"
    output.mkdir(parents=True, exist_ok=True)
    link = dry_command(stock, "libavcodec/libavcodec.a", "ffmpeg_g", " -o ffmpeg_g ")
    cc = link[0]
    obj = output / "registered-block-check.o"
    subprocess.run([cc, "-std=c17", "-O2", "-DTRACE", "-DHAVE_AV_CONFIG_H", "-I", stock,
                    "-I", source, "-I", HERE, "-Wno-shift-op-parentheses", "-Wno-pointer-sign",
                    "-c", HERE / "registered_block_check.c", "-o", obj], check=True)
    link = [x for x in link if not x.startswith("fftools/")]
    link[link.index("-o") + 1] = str(exe)
    at = link.index("-lavcodec")
    link[at:at] = [str(obj), str(native_archive)]
    subprocess.run(link, cwd=stock, check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock-build", type=Path, required=True)
    cli.add_argument("--native-archive", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    check(args.stock_build.resolve(), args.native_archive.resolve(), args.out.resolve())
