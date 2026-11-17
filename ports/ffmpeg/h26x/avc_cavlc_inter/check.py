"""Compile the unchanged inter branch from the pinned FFmpeg source and compare all cache effects."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path, help="configured FFmpeg 8.1.1 stock build")
    p.add_argument("link", type=Path, help="external Surface library and headers")
    args = p.parse_args()
    source = (args.stock / "src/libavcodec/h264_cavlc.c").read_text()
    start = source.index("if(partition_count==4){")
    end = source.index("\n    if(IS_INTER(mb_type))\n        write_back_motion", start)
    prototype = ("static int stock_inter(const H264Context *h, H264SliceContext *sl, int partition_count, "
                 "unsigned *mode, int *allowed)\n{\n"
                 "    unsigned mb_type = *mode;\n    int dct8x8_allowed = *allowed;\n")
    function = prototype + source[start:end] + "\n    *mode=mb_type; *allowed=dct8x8_allowed; return 0;\n}\n"
    with TemporaryDirectory() as temp:
        out = Path(temp)
        unit = out / "compare.c"
        unit.write_text((HERE / "check.c").read_text().replace('#include "pinned_inter_reference.h"', function))
        exe = out / "check"
        subprocess.run(["make", "-s", "-C", args.stock.resolve(), "-f", "Makefile", "-f", HERE.parent / "service_check.mk",
                        "CHECK_SOURCE=" + str(unit), "CHECK_LIB=" + str(args.link.resolve() / "libvive_avc_cavlc_inter.a"),
                        "CHECK_OUT=" + str(exe), exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
