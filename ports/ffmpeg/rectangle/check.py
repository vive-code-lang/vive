"""Compare every FFmpeg fill width with its checked worker and untouched padding."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

if __name__ == "__main__":
    command = argparse.ArgumentParser(description=__doc__)
    command.add_argument("stock", type=Path, help="configured unmodified FFmpeg 8.1.1 build")
    command.add_argument("archive", type=Path)
    command.add_argument("--cc", default="cc")
    args = command.parse_args()
    stock = args.stock.resolve()
    with tempfile.TemporaryDirectory() as scratch:
        exe = Path(scratch) / "rectangle-check"
        for wide in (0, 1):
            subprocess.run([args.cc, "-std=c17", "-O2", "-I", stock, "-I", (stock / "src").resolve(),
                            "-I", HERE, f"-DRECTANGLE_WIDE={wide}", HERE / "probe.c",
                            args.archive.resolve(), "-o", exe], check=True)
            subprocess.run([exe], check=True)
