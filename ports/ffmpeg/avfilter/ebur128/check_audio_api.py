"""Compare the registered meter's readonly AVOptions, metadata, clocks and retained audio."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from upstream.api_client import build_test_client


def observe(exe, directory):
    client = build_test_client(exe.resolve().parent, Path(__file__).with_name("live_audio.c"), directory/"audio-meter")
    return subprocess.check_output([client]).decode().splitlines()


def compare(stock, selected, directory):
    a,b = (observe(exe,directory) for exe in (stock,selected))
    if len(a)!=len(b):
        raise ValueError(f"stock yielded {len(a)} records, selected {len(b)}")
    for x,y in zip(a,b):
        if x != y:
            identity = " ".join(x.split()[:3])
            af,bf = x.split()[3:],y.split()[3:]
            i = next((i for i,(p,q) in enumerate(zip(af,bf)) if p!=q), min(len(af),len(bf)))
            raise ValueError(f"public audio meter at {identity}: {af[i:i+1]} / {bf[i:i+1]}")
    frames = sum(line.split()[2].isdigit() for line in a)
    if not frames:
        raise ValueError("no public audio frames")
    print(f"ebur128 audio API: {frames} matching frame/metadata/readonly-option records and "
          f"{len(a)-frames} initial/EOF snapshots in four rounding modes")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("selected",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as path:
        compare(args.stock,args.selected,Path(path))
