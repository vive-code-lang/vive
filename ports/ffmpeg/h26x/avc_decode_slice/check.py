"""Compare both H.264 slice drivers against the same scripted decoder services."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(stock, exports, cc, work):
    source = (stock / "src").resolve()
    body = (source / "libavcodec/h264_slice.c").read_text()
    start = body.index("static void predict_field_decoding_flag(")
    end = body.index("/**\n * Call decode_slice()", start)
    (work / "stock_slice_loop.h").write_text(body[start:end])
    exe = work / "slice-loop-check"
    subprocess.run([cc, "-std=c17", "-O2", "-DTRACE", "-DHAVE_AV_CONFIG_H", "-I", stock,
                    "-I", source, "-I", work, "-I", HERE, HERE / "probe.c",
                    exports / "libvive_avc_decode_slice.a", stock / "libavutil/libavutil.a",
                    "-lm", "-lpthread", "-o", exe], check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="unmodified pin configured for H.264")
    parser.add_argument("exports", type=Path, help="registered slice worker archive directory")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as path:
        check(args.stock.resolve(), args.exports.resolve(), args.cc, Path(path))
