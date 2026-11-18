"""Compare public scaler admission, chosen chroma sampling and fixed-point steps."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe
from swscale.instrument import public_runs


def check(runs):
    cases = events = 0
    for cpu, group, left, right in runs:
        header = None
        for a, b in zip(left, right, strict=True):
            if a.startswith(b"grid "):
                header = a
                cases += 1
            if a.startswith(b" event "):
                events += 1
            if a != b:
                raise ValueError(f"CPU dispatch {cpu}, {group}, {header}\nstock: {a}\nVive:  {b}")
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
        check(public_runs(stock,vive,a.stock.resolve(),a.cc,Path(tmp),HERE / "probe.c"))
        for build, exe, libs in ((a.stock, stock, None), (a.vive, vive, a.link)):
            probe(build.resolve(), exe, a.cc, libs, HERE / "storage_probe.c")
        for cpu in ("0", "1"):
            expected, actual = (subprocess.check_output([exe, cpu]) for exe in (stock, vive))
            if expected != actual:
                i = next(i for i, (x, y) in enumerate(zip(expected, actual)) if x != y)
                raise ValueError(f"sample storage, CPU {cpu}, byte {i}: {expected[i]} != {actual[i]}")
            print(f"CPU {cpu}: 128 storage plans and full binary32 tables matched, {len(actual)} bytes")
