"""Verify HEVC cross-component decoding on real CABAC states and range-extension streams."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from h26x.hevc_scaling.check import relink

CASES = ("QMATRIX_A_RExt_Sony_1", "PERSIST_RPARAM_A_RExt_Sony_3", "IPCM_B_RExt_NEC",
         "WPP_HIGH_TP_444_8BIT_RExt_Apple_2", "Main_422_10_A_RExt_Sony_1")


def check(stock, checked, samples, cc):
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        source = (checked / "src").resolve()
        obj = tmp / "check.o"
        subprocess.run([cc, "-std=c11", "-I", checked, "-I", source, "-I", source / "libavcodec",
                        "-I", HERE, "-c", HERE / "check.c", "-o", obj], check=True)
        relink(checked, obj, tmp / "check", probe=True)
        subprocess.run([tmp / "check"], check=True)
    for unit, roots in (("hevcdec", ("apply", "begin")), ("cabac", ("apply",))):
        symbols = subprocess.check_output(["nm", "-u", checked / "libavcodec/hevc" / (unit + ".o")], text=True)
        assert all("vive_hevc_cross_" + root in symbols for root in roots)
    for build in (stock, checked):
        targets = ["fate-hevc-conformance-" + name for name in CASES]
        subprocess.run(["make", *targets, "SAMPLES=" + str(samples)], cwd=build, check=True)
        for target in targets:
            name = target.removeprefix("fate-")
            row = (build / "tests/data/fate" / (name + ".rep")).read_text().split(":")
            assert row[:2] == [name, "0"], row
        print(f"{build.name}: {len(targets)} upstream HEVC references matched")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--checked", type=Path, required=True)
    cli.add_argument("--samples", type=Path, required=True)
    cli.add_argument("--cc", default="cc")
    a = cli.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
