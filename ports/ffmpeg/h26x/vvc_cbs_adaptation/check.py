"""Exercise VVC ALF, LMCS and scaling-list syntax through the codec registry."""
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
from h26x.tests.cbs_probe import compile_probe


def check(stock, checked, samples, cc):
    for build, expected in ((stock, set()), (checked, {"vive_vva_aps"})):
        actual = {x.lstrip("_") for x in subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h266.o"],
                                                                  text=True).split() if x.lstrip("_").startswith("vive_vva_")}
        if actual != expected:
            raise ValueError(f"unexpected VVC APS imports: {actual}")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        a, b = (subprocess.check_output([compile_probe(build, tmp, HERE / "probe.c", cc, "direct-" + build.name)])
                for build in (stock, checked))
        if a != b:
            at = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y), min(len(a), len(b)))
            raise ValueError(f"APS differs at byte {at} (stock {len(a)}, Surface {len(b)})")
        print(f"{len(a)} signed coefficients, trace, cursor and syntax observation bytes match")
        ports = [program(build, tmp, cc) for build in (stock, checked)]
        for name in ("vvc/wpp-single-slice-pic.vvc", "vvc-conformance/APSMULT_A_4.bit",
                     "vvc-conformance/SCALING_A_1.bit"):
            sample = samples / name
            compare(ports, "units", nals(sample.read_bytes()))
            traces = [remux(d / "ffmpeg", "vvc", sample, "trace_headers", trace=True) for d in (stock, checked)]
            if not traces[0][1] or traces[0] != traces[1]:
                raise ValueError(f"registered trace differs for {name}")
            a, b = [remux(d / "ffmpeg", "vvc", sample, "vvc_metadata=aud=insert")[0] for d in (stock, checked)]
            if not a or a != b or a == remux(stock / "ffmpeg", "vvc", sample, None)[0]:
                raise ValueError(f"registered VVC rewrite differs for {name}")
            print(f"{name}: {len(traces[0][1])} trace rows and {len(a)} metadata bytes match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
