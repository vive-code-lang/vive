"""Compare retained histogram pictures and their per-plane samples through libavfilter."""
import argparse
from io import BytesIO
from pathlib import Path
import subprocess
import tempfile

from upstream.api_client import build_test_client


def observe(exe, directory):
    probe = build_test_client(exe.resolve().parent, Path(__file__).with_name("held.c"), directory/"histogram-graph")
    stream = BytesIO(subprocess.check_output([probe]))
    pictures = []
    while header := stream.readline():
        fields = header.decode().split()
        width,height = map(int,fields[-2:])
        data = stream.read(4*width*height)
        if len(data)!=4*width*height:
            raise ValueError(f"truncated histogram frame {header!r}")
        pictures.append((fields,width,height,data))
    return pictures


def compare_held(stock, selected):
    with tempfile.TemporaryDirectory() as tmp:
        a,b = (observe(exe,Path(tmp)) for exe in (stock,selected))
    if not a or len(a)!=len(b):
        raise ValueError(f"histogram frame count {len(a)}/{len(b)}")
    for (head,w,h,x),(other,_,_,y) in zip(a,b):
        if head!=other:
            raise ValueError(f"histogram timing {head} / {other}")
        if x!=y:
            changes = []
            for p,name in enumerate("YUVA"):
                base=p*w*h
                for i,(u,v) in enumerate(zip(x[base:base+w*h],y[base:base+w*h])):
                    if u!=v:
                        changes.append(f"{name}[{i%w},{i//w}]={u}/{v}")
                        break
            raise ValueError("histogram "+" ".join(head)+": "+", ".join(changes))
    print(f"ahistogram API: {len(a)} exact held pictures and timestamps, {len(a)*4} matching YUVA planes "
          "across four host rounding modes")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("selected",type=Path)
    args=parser.parse_args()
    compare_held(args.stock,args.selected)
