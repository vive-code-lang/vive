"""Compare Dolby Vision extension blocks and unaligned output cursors to FFmpeg's encoder."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, provider, cc, sanitizers):
    files = Path(__file__).resolve().parent
    source = stock / "src"
    reference = (source / "libavcodec/dovi_rpuenc.c").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "original_extensions.h").write_text(
            reference[reference.index("static int av_q2den("):reference.index("int ff_dovi_rpu_generate(")])
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitizers else []
        exe = work / "extensions"
        subprocess.run([cc, "-std=c17", "-O1", *flags, "-I", work, "-I", stock, "-I", source,
                        "-I", provider, files / "extensions_probe.c", provider / "libvive_dovi_encoder.a",
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a", "-lm",
                        "-pthread", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("provider", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    check(args.stock.resolve(), args.provider.resolve(), args.cc, args.sanitizers)
