"""Compare the Surface packet sequence with FFmpeg 8.1.1's scheduler.

Pass the pinned FFmpeg source directory and a configured FFmpeg build directory.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()

    decoder = (args.source / "libavcodec/jpeg2000dec.c").read_text()
    begin = decoder.index("static int jpeg2000_decode_packets_po_iteration(")
    end = decoder.index("/* TIER-1 routines */", begin)
    with tempfile.TemporaryDirectory(prefix="j2kp-orders-") as temp:
        work = Path(temp)
        (work / "stock_scheduler.inc").write_text(decoder[begin:end])
        module = HERE / "orders.vive"
        subprocess.run([args.native, "export-many", module, work, "j2kp_orders", "vive_j2kp_orders",
                        "--trust-foreign-module", module], check=True)
        binary = work / "orders"
        subprocess.run([args.cc, "-O2", "-std=c11", "-I", work, "-I", HERE,
                        "-I", args.build, "-I", args.source, "-I", CORE / "runtime",
                        work / "vive_j2kp_orders.c", HERE / "orders_check.c", "-o", binary], check=True)
        subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()
