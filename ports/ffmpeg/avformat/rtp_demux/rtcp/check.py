"""Compare reports, feedback, NAT punches, compound parsing and timing against pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("library", type=Path)
    args = parser.parse_args()
    lib = args.library.resolve()
    binary = lib.parent / "rtcp-control"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE.parents[2] / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={lib}", f"CHECK_OUT={binary}", binary],
                   cwd=args.stock_build, check=True)
    subprocess.run([binary], check=True)
