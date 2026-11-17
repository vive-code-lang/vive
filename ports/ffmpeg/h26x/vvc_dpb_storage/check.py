"""Qualify VVC DPB allocation, concealment and failure cleanup against the pinned decoder."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs.check import compile_options
from h26x.tests.vvc_conformance import decoded_references
from qoi_upstream_check import link_line
from h26x.vvc_dpb_storage.build import ROOTS


def probe(build, directory, cc, label, corrected=False):
    source = build / "src"
    if corrected:
        tree = directory / "corrected"
        name = Path("libavcodec/vvc/refs.c")
        (tree / name).parent.mkdir(parents=True, exist_ok=True)
        copyfile(source / name, tree / name)
        subprocess.run(["git", "apply", HERE / "native-pending-frame.patch"], cwd=tree,
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(directory)}, check=True)
    obj, exe = directory / (label + ".o"), directory / label
    options = ["-I", tree, "-I", source / "libavcodec/vvc"] if corrected else []
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", *options, "-I", build,
                    "-I", source, "-I", HERE, *compile_options(build), "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [value for value in link_line(build) if not value.endswith(".o")]
    args[1:1] = [obj]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return subprocess.check_output([exe, "0" if label == "stock" else "1"])


def check(stock, checked, samples, cc, temp):
    for build, enabled in ((stock, False), (checked, True)):
        names = {s.lstrip("_") for s in subprocess.check_output(["nm", "-u", build / "libavcodec/vvc/refs.o"],
                                                                 text=True).split() if s.lstrip("_").startswith("vive_vds_")}
        if names != ({"vive_" + root for root in ROOTS} if enabled else set()):
            raise ValueError(f"unexpected checked DPB roots in {build}: {names}")
    a = probe(stock, temp, cc, "stock")
    b = probe(checked, temp, cc, "checked")
    c = probe(stock, temp, cc, "control", corrected=True)
    if not a or not (a == b == c):
        raise ValueError(f"DPB service order or concealment differs: {a!r} {b!r} {c!r}")
    print("Seven allocation failure positions, publication, retry and three software depths plus hardware-hook modes matched.")
    print("Pinned pre-pixel refusals retained the SPS and PPS; corrected-native and Surface released both.")
    decoded_references(checked, samples, temp / "fate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc, Path(tmp))
