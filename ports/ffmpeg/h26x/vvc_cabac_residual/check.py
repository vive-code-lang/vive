"""Compare VVC residual coefficients, CABAC histories and official decoded pictures."""
import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.vvc_cabac_residual.build import ROOTS
from h26x.vvc_parser.check import fate_targets
from qoi_upstream_check import link_line


def client(build, out, name, cc):
    obj, exe = out / (name + ".o"), out / name
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src", "-c",
                    HERE / "probe.c", "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def fate(build, scratch, samples, name, opts):
    reports = scratch / "tests/data/fate"
    reports.mkdir(parents=True, exist_ok=True)
    command = shlex.join(["framecrc", "-threads", "1", *map(str, opts)])
    subprocess.run([build / "src/tests/fate-run.sh", "fate-" + name, samples, "", build, command], cwd=scratch,
                   check=True)
    if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
        raise ValueError(f"invalid FATE report for {name} in {build}")


def check(stock, checked, samples, cc):
    roots = {"vive_" + r for r in ROOTS}
    for build, expected in ((stock, set()), (checked, roots)):
        names = subprocess.check_output(["nm", "-u", build / "libavcodec/vvc/cabac.o"], text=True).split()
        got = {n.lstrip("_") for n in names} & roots
        if got != expected:
            raise ValueError(f"unexpected VVC residual roots in {build}: {got}")
    with tempfile.TemporaryDirectory() as temp:
        w = Path(temp)
        exes = [client(b, w, label, cc) for b, label in ((stock, "stock"), (checked, "surface"))]
        outputs = [subprocess.check_output([exe]) for exe in exes]
        if outputs[0] != outputs[1] or not outputs[0]:
            for i in range(49 * 24):
                a, b = [subprocess.check_output([exe, str(i)]) for exe in exes]
                if a != b:
                    off = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                    raise ValueError(f"residual case {i} differs at observation byte {off}: {a[off:off+16]!r}, {b[off:off+16]!r}")
            raise ValueError("stateful residual observations differ")
        print(f"1,008 transform/flag sequences across 42 block shapes: {len(outputs[0])} coefficient, context, cursor and state bytes match", flush=True)
        cases = list(fate_targets(stock / "src", samples))
        with ThreadPoolExecutor() as pool:
            futures = [pool.submit(fate, build, w / label / name, samples, name, opts)
                       for label, build in (("fate-stock", stock), ("fate-surface", checked)) for name, opts in cases]
            for f in futures:
                f.result()
        print(f"{len(cases)} VVC decoder FATE references passed on each build")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        p.add_argument(arg, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
