"""Compare the public scaler's child tree, gamma tables, partial owners and output."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe
from swscale.instrument import interpose_utils, public_runs


def compare(runs, mode):
    counts = [0, 0, 0]
    for cpu, group, lefts, rights in runs:
        case = b""
        for left, right in zip(lefts, rights, strict=True):
            if left.startswith(b"case "):
                case = left
                counts[0] += 1
            if left.startswith(b"pixels "):
                counts[1] += 1
            if left.startswith(b"result -"):
                counts[2] += 1
            if left != right:
                at = next((i for i, pair in enumerate(zip(left,right)) if pair[0] != pair[1]), min(len(left),len(right)))
                raise ValueError(f"dispatch {cpu}, {group}, {case.decode()}, byte {at}: stock {left[at:at+120]!r}, Vive {right[at:at+120]!r}")
    print(f"{mode}: {counts[0]} public child plans including {counts[2]} refusals and {counts[1]} rendered frames match under scalar and native dispatch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for n in ("stock","vive","link"):
        parser.add_argument("--"+n,type=Path,required=True)
    parser.add_argument("--cc",default="clang")
    a=parser.parse_args()
    with TemporaryDirectory() as tmp:
        for fault in (False,True):
            exes=[]
            for name,build,link in (("stock",a.stock.resolve(),None),("vive",a.vive.resolve(),a.link.resolve())):
                exe=Path(tmp)/name
                objects=[]
                if fault:
                    obj=exe.with_suffix(".o")
                    interpose_utils(build,link,a.cc,obj,HERE/"fault.h")
                    objects.append(obj)
                probe(build,exe,a.cc,link,HERE/"probe.c",cflags=("-DSWK_FAULT_BUILD",) if fault else (),objects=objects)
                exes.append(exe)
            runs=public_runs(*exes,a.stock.resolve(),a.cc,Path(tmp),HERE/"probe.c")
            compare(runs,"injected failures" if fault else "public API")
