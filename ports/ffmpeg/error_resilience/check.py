"""Compare the public error-concealment engine and its pixel and motion kernels with FFmpeg."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent


def check(stock: Path, archive: Path) -> None:
    with TemporaryDirectory(prefix="ffmpeg-er-") as directory:
        for source in ("check.c", "motion_check.c", "pixels_check.c"):
            executable = Path(directory) / Path(source).stem
            subprocess.run(
                ["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                 f"CHECK_SOURCE={HERE / source}", f"CHECK_LIB={archive.resolve()}",
                 f"CHECK_OUT={executable}", executable],
                cwd=stock, check=True,
            )
            subprocess.run([executable], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured and built FFmpeg 8.1.1 stock tree")
    parser.add_argument("archive", type=Path, help="registered libvive_error_resilience.a")
    args = parser.parse_args()
    check(args.stock, args.archive)
