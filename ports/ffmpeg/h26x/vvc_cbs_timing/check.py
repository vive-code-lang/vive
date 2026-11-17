"""Qualify VVC timing syntax, independent HRD banks and registered streams."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.cbs.check import remux
from h26x.vvc_cbs.check import compare, nals, program
from h26x.vvc_cbs_timing.build import ROOTS
from h26x.tests.cbs_probe import compile_probe


def run(stock, checked, samples, cc):
    for build, active in ((stock, False), (checked, True)):
        actual = {x.lstrip("_") for x in subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h266.o"],
                                                                  text=True).split()
                  if x.lstrip("_").startswith("vive_vvt_")}
        if actual != ({"vive_"+x for x in ROOTS} if active else set()):
            raise ValueError(f"VVC timing roots differ: {actual}")
    with tempfile.TemporaryDirectory() as path:
        tmp = Path(path)
        a = compile_probe(stock, tmp, HERE / "probe.c", cc, "original")
        b = compile_probe(checked, tmp, HERE / "probe.c", cc, "surface")
        c = compile_probe(stock, tmp, HERE / "probe.c", cc, "corrected", native_patches=(HERE / "native-vcl-hrd.patch", HERE / "native-dpb-latency.patch"))
        for name in ("vui", "timing"):
            base, port = (subprocess.check_output([p, name]) for p in (a, b))
            if base != port:
                at = next((i for i,(x,y) in enumerate(zip(base,port)) if x != y), min(len(base),len(port)))
                raise ValueError(f"{name} differs at byte {at}")
            print(f"{name}: {len(base)} field, cursor and encoded observation bytes match")
        for case in ("schedules", "latency"):
            legacy, surface, control = [subprocess.check_output([client, case, fixed])
                                        for client, fixed in ((a, "0"), (b, "1"), (c, "1"))]
            if legacy == surface or surface != control:
                raise ValueError(f"{case} differs from its original or corrected expectations")
            print("original", legacy.decode().strip())
            print("Surface and corrected native", surface.decode().strip())
        programs = [program(build, tmp, cc) for build in (stock, checked)]
        names = ("vvc/Hierarchical.bit", "vvc-conformance/OPI_B_3.bit",
                 "vvc-conformance/VPS_A_3.bit", "vvc-conformance/DCI_A_3.bit")
        for name in names:
            sample = samples / name
            compare(programs, "units", nals(sample.read_bytes()))
            outputs = [remux(build / "ffmpeg", "vvc", sample, "trace_headers", trace=True) for build in (stock, checked)]
            if outputs[0] != outputs[1] or not outputs[0][1]:
                raise ValueError(f"{name} trace differs")
            print(f"{name}: {len(outputs[0][1])} trace rows and complete unit reads/writes match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
