"""Compare public scaler admission, chosen chroma sampling and fixed-point steps."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe


def check(stock, vive):
    cases = events = 0
    for cpu in ("0", "1"):
        left, right = [subprocess.check_output([exe, cpu], text=True).splitlines() for exe in (stock, vive)]
        header = None
        for a, b in zip(left, right, strict=True):
            if a.startswith("grid "):
                header = a
                cases += 1
            if a.startswith(" event "):
                events += 1
            if a != b:
                raise ValueError(f"CPU dispatch {cpu}, {header}\nstock: {a}\nVive:  {b}")
    print(f"{cases} public scaler initializations and {events} diagnostic snapshots match across scalar and native dispatch")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--vive", required=True, type=Path)
    p.add_argument("--link", required=True, type=Path)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    with TemporaryDirectory() as tmp:
        stock, vive = Path(tmp) / "stock", Path(tmp) / "vive"
        probe(a.stock.resolve(), stock, a.cc, None, HERE / "probe.c")
        probe(a.vive.resolve(), vive, a.cc, a.link.resolve(), HERE / "probe.c")
        check(stock, vive)
