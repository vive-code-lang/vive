"""Compare the encoder's public configuration entry points to the pinned FFmpeg source."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def check(stock, provider, cc, cflags):
    source = stock / "src"
    original = (source / "libavcodec/dovi_rpuenc.c").read_text()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        (work / "stock_configure.inc").write_text(
            original[original.index("static const struct {"):original.index("/* Compares only the static DM")])
        exe = work / "configure-client"
        subprocess.run([cc, "-std=c17", "-O1", *cflags, "-I", work, "-I", stock, "-I", source,
                        "-I", provider, Path(__file__).with_name("configure_client.c"),
                        provider / "libvive_dovi_encoder.a", stock / "libavcodec/libavcodec.a",
                        stock / "libavutil/libavutil.a", "-lm", "-pthread", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("provider", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    check(args.stock.resolve(), args.provider.resolve(), args.cc,
          ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitizers else [])
