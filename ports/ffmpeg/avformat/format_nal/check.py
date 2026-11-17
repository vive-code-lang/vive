"""Exercise the public avformat NAL helpers and AVC/HEVC fragmented MOV packet conversion."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def compare(stock, vive, samples):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk",
                    f"NAL_STOCK_SRC={(stock / 'src').resolve()}", "format-nal-client"],
                   cwd=vive, check=True)
    subprocess.run([vive / "format-nal-client"], check=True)
    for fmt, sample in (("h264", "h264/bbc2.sample.h264"), ("hevc", "hevc-conformance/CONFWIN_A_Sony_1.bit")):
        args = ["-v", "error", "-fflags", "+genpts+bitexact", "-f", fmt, "-i", samples / sample,
                "-map", "0:v", "-c", "copy", "-f", "mp4", "-movflags", "empty_moov+frag_keyframe",
                "pipe:1"]
        a, b = (subprocess.check_output([tree / "ffmpeg", *args]) for tree in (stock, vive))
        assert a == b and b"mdat" in a
        print(f"{fmt} fragmented MP4 matched all {len(a)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for param in ("stock", "vive", "samples"):
        parser.add_argument(param, type=Path)
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve(), args.samples.resolve())
