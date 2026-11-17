"""Compare codec admission, native lock lifetimes, and serial and slice job callbacks."""
import argparse
import difflib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.api_client import build_test_client


def check(stock, vive):
    drivers = ["dispatch_check.c"]
    if "#define HAVE_THREADS 1" in (stock / "config.h").read_text():
        drivers.append("admission_check.c")
    with tempfile.TemporaryDirectory() as tmp:
        for driver in drivers:
            rows = []
            for build in (stock, vive):
                program = build_test_client(build, HERE / driver, Path(tmp) / "check")
                rows.append(subprocess.check_output([program], text=True).splitlines())
            if rows[0] != rows[1]:
                raise ValueError("\n".join(difflib.unified_diff(*rows, "stock", "Surface")))
            print(f"{len(rows[0])} {driver.removesuffix('_check.c')} observations matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve())
