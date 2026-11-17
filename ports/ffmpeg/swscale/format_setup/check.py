"""Compare normalized formats, ownership and all XYZ transfer coefficients in each rounding mode."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from swscale.registered.check import probe


def compare(exes):
    data=[subprocess.check_output([exe,"formats"]).splitlines() for exe in exes]
    for a,b in zip(*data,strict=True):
        if a!=b:
            raise ValueError(f"pixel format differs: stock {a}, Vive {b}")
    size=0
    for mode in range(4):
        a,b=[subprocess.check_output([exe,str(mode)]) for exe in exes]
        if a!=b:
            at=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
            raise ValueError(f"rounding {mode}, byte {at}, stock {a[at:at+8].hex()}, Vive {b[at:at+8].hex()}")
        refused,_,_,_,same,shared=struct.unpack_from("=6i",a)
        size+=len(a)-60
    print(f"{len(data[0])} source/destination aliases and {size} transfer-table bytes matched in four rounding modes; "
          f"denied allocation returned {refused}, repeated identity {same}, shared between contexts {shared}")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for option in ("stock","vive","link"):
        parser.add_argument("--"+option,type=Path,required=True)
    parser.add_argument("--cc",default="clang")
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe=[Path(tmp)/n for n in ("stock","vive")]
        for target,build,link in zip(exe,(args.stock,args.vive),(None,args.link)):
            probe(build.resolve(),target,args.cc,link.resolve() if link else None,HERE/"probe.c")
        compare(exe)
