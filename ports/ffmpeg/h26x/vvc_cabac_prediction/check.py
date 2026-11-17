"""Compare prediction CABAC state after each operation and VVC's official decoded pictures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.vvc_cabac_prediction.build import ROOTS
from h26x.vvc_parser.check import fate_targets
from qoi_upstream_check import link_line


def direct(build, work, cc):
    obj, exe = work / "prediction.o", work / "prediction"
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    argv = [x for x in link_line(build) if not x.endswith(".o")]
    argv.insert(1, obj)
    argv[argv.index("-o") + 1] = exe
    subprocess.run(argv, cwd=build, check=True)
    return subprocess.check_output([exe])


def check(stock, checked, samples, cc):
    expected = {"vive_" + n for n in ROOTS}
    for build, required in ((stock, set()), (checked, expected)):
        obj = build / "libavcodec/vvc/cabac.o"
        names = {x.lstrip("_") for x in subprocess.check_output(["nm", "-u", obj], text=True).split()}
        if (names & expected) != required:
            raise ValueError(f"{obj}: unexpected prediction imports {names & expected}")
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        a, b = (direct(build, work, cc) for build in (stock, checked))
        if not a or a != b:
            x, y = a.splitlines(), b.splitlines()
            at = next((i for i, (s, t) in enumerate(zip(x, y)) if s != t), min(len(x), len(y)))
            raise ValueError(f"prediction record {at} differs: {x[at:at+1]!r} != {y[at:at+1]!r}")
        print(f"512 arithmetic streams, {len(a)} identical result, motion, cursor and adaptive-state observation bytes")
        tests = list(fate_targets((stock / "src").resolve(), samples))
        def run(case):
            name, options = case
            directory = work / name
            reports = directory / "tests/data/fate"
            reports.mkdir(parents=True)
            command = shlex.join(["framecrc", *map(str, options)])
            subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name, samples, "", checked, command],
                           cwd=directory, check=True)
            if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                raise ValueError(f"incomplete {name} FATE reference")
        with ThreadPoolExecutor() as jobs:
            list(jobs.map(run, tests))
        print(f"{len(tests)} official VVC decoded-frame references matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
