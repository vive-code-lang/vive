"""Compare VPS syntax, output-layer-set classification and retained HRD schedules."""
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
    for build, active in ((stock,False),(checked,True)):
        names = {word.lstrip("_") for word in subprocess.check_output(["nm", "-u", build/"libavcodec/cbs_h266.o"],
                                                                      text=True).split()
                 if word.lstrip("_").startswith("vive_vvps_")}
        if names != ({"vive_vvps_vps"} if active else set()):
            raise ValueError(f"unexpected VPS roots in {build}: {names}")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        original = compile_probe(stock, tmp, HERE / "probe.c", cc, "original")
        port = compile_probe(checked, tmp, HERE / "probe.c", cc, "surface",
                             defines=("-DCHECKED_TIMING_ARRAY", "-DCHECKED_GRAPH"))
        control = compile_probe(stock, tmp, HERE / "probe.c", cc, "corrected",
                                defines=("-DCHECKED_TIMING_ARRAY",), native_patches=(HERE / "native-ols-timing.patch",))
        a,b = (subprocess.check_output([p,"sets"]) for p in (original,port))
        if not a or a!=b:
            at = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
            raise ValueError(f"VPS syntax histories differ at byte {at}")
        print(f"{len(b)} VPS layer-set syntax and partial-write observation bytes match")
        print(subprocess.check_output([port,"closure"],text=True).strip())
        old,new,native = [subprocess.check_output([p,"schedules"]) for p in (original,port,control)]
        if new!=native or new==old:
            raise ValueError("original and corrected VPS records disagree with their reference streams")
        print("original",old.decode().strip())
        print("Surface and corrected native",new.decode().strip())
        clients = [program(b,tmp,cc) for b in (stock,checked)]
        for name in ("vvc-conformance/OPI_B_3.bit", "vvc-conformance/VPS_A_3.bit", "vvc/Hierarchical.bit"):
            sample = samples/name
            compare(clients,"units",nals(sample.read_bytes()))
            rows = [remux(d/"ffmpeg","vvc",sample,"trace_headers",trace=True) for d in (stock,checked)]
            if rows[0]!=rows[1] or not rows[0][1]:
                raise ValueError(f"VPS stream trace differs for {name}")
            print(f"{name}: {len(rows[0][1])} trace records and unit rewrites match")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ("stock","checked","samples"):
        cli.add_argument(arg,type=Path)
    cli.add_argument("--cc",default=os.environ.get("CC","cc"))
    a=cli.parse_args()
    check(a.stock.resolve(),a.checked.resolve(),a.samples.resolve(),a.cc)
