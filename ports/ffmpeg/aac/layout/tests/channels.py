"""Compare AAC PCE channel order and implicit element selection to the pinned decoder."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, provider, cc, sanitizers):
    src = stock / "src"
    original = (src / "libavcodec/aac/aacdec.c").read_text()

    def section(start, end):
        first = original.index(start)
        return original[first:original.index(end, first)]

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "stock_channels.h").write_text(
            section("static int count_channels(", "/**") +
            section("struct elem_to_channel {", "static void copy_oc(") +
            section("int ff_aac_set_default_channel_config(", "/**"))
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitizers else []
        exe = work / "channels"
        subprocess.run([cc, "-std=c17", "-O1", *flags, "-I", work, "-I", stock, "-I", src,
                        "-I", provider, Path(__file__).with_name("channels_probe.c"),
                        provider / "libvive_aac_layout.a", stock / "libavcodec/libavcodec.a",
                        stock / "libavutil/libavutil.a", "-lm", "-pthread", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("provider", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    check(args.stock.resolve(), args.provider.resolve(), args.cc, args.sanitizers)
