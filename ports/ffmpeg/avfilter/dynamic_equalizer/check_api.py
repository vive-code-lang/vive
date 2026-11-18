"""Compare selected and stock dynamic equalizer planes across runtime commands."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile
from upstream.api_client import build_test_client


def collect(ffmpeg, directory):
    client=build_test_client(ffmpeg.resolve().parent,Path(__file__).with_name("live.c"),directory/"observe")
    data=subprocess.check_output([client])
    pos=0
    while pos < len(data):
        header=struct.unpack_from("=6I",data,pos)
        start=pos+24
        pos=start+header[3]*header[5]*2
        yield header,data[start:pos]


def check(stock,candidate):
    with tempfile.TemporaryDirectory() as scratch:
        a,b=(list(collect(exe,Path(scratch))) for exe in (stock,candidate))
    if len(a)!=len(b):raise ValueError(f"live frame count differs: {len(a)}/{len(b)}")
    for (h,expected),(g,actual) in zip(a,b):
        if h!=g:raise ValueError(f"frame shape differs: {h} / {g}")
        if expected!=actual:
            width=h[3]
            i=next(i for i,(left,right) in enumerate(zip(expected,actual)) if left!=right)//width
            off=i*width
            raise ValueError(f"round {h[0]} mode {h[1]-1} exceptional {h[2]} f{8*width} frame {h[4]}, "
                             f"channel {i//h[5]} sample {i%h[5]}: {expected[off:off+width].hex()} / {actual[off:off+width].hex()}")
    print(f"adynamicequalizer: {len(a)} held/writable frames and {sum(h[5]*2 for h,_ in a)} "
          f"plane samples matched across four modes and eight command transitions")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("candidate",type=Path)
    args=parser.parse_args()
    check(args.stock,args.candidate)
