"""Compare HEVC syntax cursor histories, typed fields, traces and surviving references."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs.check import compare, compile_options, verify_imports
from h26x.hevc_cbs_rbsp.build import ROOTS
from qoi_upstream_check import link_line


def probe(build, directory, name, cc):
    src = (build / "src").resolve()
    obj, exe = directory / (name + ".o"), directory / name
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", src, *compile_options(build),
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def run(stock, checked, samples, cc):
    verify_imports(stock, ROOTS, False)
    verify_imports(checked, ROOTS, True)
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        controls = [probe(b, directory, n, cc) for b, n in ((stock, "stock"), (checked, "surface"))]
        for section in ("header", "packing", "payloads"):
            a, b = [subprocess.check_output([exe, section]) for exe in controls]
            if not a or a != b:
                first = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{section} differs at {first}: {a[first:first+45]!r} != {b[first:first+45]!r}")
            print(f"{section}: {len(a)} bytes of trace, cursor and field observations match")
    compare(stock, checked, samples, cc)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
