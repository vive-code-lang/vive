"""Compare registered VVC picture headers, partial syntax and full-width metadata."""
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
from h26x.tests.cbs_probe import compile_probe
from h26x.vvc_cbs.check import compare, nals, program


def check(stock, checked, samples, cc):
    for build, expected in ((stock, set()), (checked, {"vive_vph_header"})):
        actual = {word.lstrip("_") for word in subprocess.check_output(["nm", "-u", build/"libavcodec/cbs_h266.o"],
                                                                      text=True).split() if word.lstrip("_").startswith("vive_vph_")}
        if actual != expected:
            raise ValueError(f"unexpected PH imports: {actual}")
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        p = HERE / "probe.c"
        stock_probe = compile_probe(stock, tmp, p, cc, "original")
        port = compile_probe(checked, tmp, p, cc, "surface")
        correction = compile_probe(stock, tmp, p, cc, "corrected", native_patches=(HERE / "native-picture-widths.patch",))
        a,b = (subprocess.check_output([exe,"fields"]) for exe in (stock_probe, port))
        if a != b or not a:
            at = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
            raise ValueError(f"PH fields differ at byte {at}")
        print(f"{len(a)} field, cursor, trace and partial-state observation bytes match")
        original, fixed, independent = [subprocess.check_output([exe, "wide", mode])
                                        for exe,mode in ((stock_probe,"0"),(port,"1"),(correction,"1"))]
        if original == fixed or fixed != independent:
            raise ValueError("VVC field-width correction differs from control")
        print("original",original.decode().strip())
        print("Surface and corrected native",fixed.decode().strip())
        clients = [program(b,tmp,cc) for b in (stock,checked)]
        for name in ("vvc/vvc_frames_with_ltr.vvc", "vvc/Hierarchical.bit", "vvc-conformance/RAP_A_1.bit",
                     "vvc-conformance/VPS_A_3.bit", "vvc/frame-packing-not-output.vvc"):
            sample = samples/name
            compare(clients,"units",nals(sample.read_bytes()))
            a,b = [remux(d/"ffmpeg","vvc",sample,"trace_headers",trace=True) for d in (stock,checked)]
            if a!=b or not a[1]:
                raise ValueError(f"PH field trace differs for {name}")
            print(f"{name}: {len(a[1])} header trace records and complete unit rewrites match")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","checked","samples"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--cc",default=os.environ.get("CC","cc"))
    a=cli.parse_args()
    check(a.stock.resolve(),a.checked.resolve(),a.samples.resolve(),a.cc)
