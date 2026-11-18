"""Compare retained RNNoise state after each frame through the registered filter graph."""
import argparse
from io import BytesIO
import math
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_unit_probe
from avfilter.rnn_denoise.check import model


def samples():
    rng = random.Random(118)
    for n in range(240*480):
        phase=n//(48*480)
        if phase==0:
            yield .14*math.sin(n*.047)+.05*math.cos(n*.3)
        elif phase==1:
            yield rng.uniform(-.24,.24)
        elif phase==2:
            yield math.sin(n*.05171)*.03
        elif phase==3:
            yield .086 if n%722<8 else 0.
        else:
            yield .2*math.cos(n*.127*(1+1e-6*n))


def check(stock, vive, scratch):
    unit = "libavfilter/af_arnndn.c"
    network = model(scratch / "network.rnnn", 7)
    source = scratch / "input.f32"
    source.write_bytes(b"".join(struct.pack("f",x) for x in samples()))
    outputs = []
    for build in (stock, vive):
        exe = scratch / build.name
        compile_unit_probe(build, unit, HERE/"state.c", exe, source=stock/"src"/unit)
        outputs.append(BytesIO(subprocess.check_output([exe,"m="+str(network),source])))
    a,b = outputs
    frames = total = 0
    while header := a.readline():
        if header != b.readline():
            raise ValueError(f"frame {frames}: different state fields")
        tag,n = header.decode().split()
        size = int(n)
        x,y = a.read(size),b.read(size)
        if x != y:
            at = next(i for i,(v,w) in enumerate(zip(x,y)) if v != w) // 4
            raise ValueError(f"frame {frames}: {tag}[{at}] differs")
        total += size
        frames += tag=="output"
    if b.read() or frames*480*4 != source.stat().st_size:
        raise ValueError(f"{frames} complete output frames")
    print(f"{frames} frames, {total:,} identical bytes of retained state and PCM")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("vive",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.vive.resolve(), Path(tmp))
