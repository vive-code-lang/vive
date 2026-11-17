"""Compare registered VVC motion vectors and prediction fields with pinned FFmpeg."""
import argparse
import filecmp
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def capture(build, path):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "check.mk", "vvc-mv-temporal-client"],
                   cwd=build, check=True)
    with path.open("wb") as dst:
        result = subprocess.run([build / "vvc-mv-temporal-client"], stdout=dst, stderr=subprocess.PIPE, text=True)
    if result.returncode:
        raise SystemExit(f"{build}: {result.returncode}: {result.stderr.strip()}")
    return result.stderr.strip()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        left = capture(args.stock.resolve(), base / "stock")
        right = capture(args.candidate.resolve(), base / "candidate")
        if left != right or not filecmp.cmp(base / "stock", base / "candidate", shallow=False):
            raise SystemExit("motion-vector or field mismatch: " + left + " / " + right)
        subprocess.run([args.candidate.resolve() / "vvc-mv-temporal-client", "--self-reference"], check=True)
        print(f"{left}, {(base / 'stock').stat().st_size:,} identical trace bytes; short-term self-reference refused")
