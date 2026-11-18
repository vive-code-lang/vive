"""Compare macroblock decisions at the picture search boundary and encoded media bytes."""
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mpegvideo.motion_search.check import arguments, clip, configurations
from upstream.native_probe import compile_unit, relink


def check(products, scratch):
    images = scratch / "input.yuv"
    images.write_bytes(clip())
    binaries = []
    for build in products:
        obj = scratch / (build.name + ".o")
        exe = scratch / build.name
        compile_unit(build, "libavcodec/motion_est.c", HERE / "trace.c", obj)
        relink(build, obj, exe)
        binaries.append(exe)
    counts = Counter()
    streams = total = 0
    for name, opts in configurations().items():
        if name == "snow":
            continue
        outcomes = []
        path = scratch / "decisions"
        for exe in binaries:
            path.unlink(missing_ok=True)
            cmd = arguments(*opts)
            cmd[cmd.index("pipe:0")] = str(images)
            data = subprocess.check_output([exe, "-nostdin", *cmd],
                                            env={**os.environ,"VIVE_PICTURE_TRACE":str(path)})
            outcomes.append((path.read_text().splitlines(),data))
        (a,expected),(b,actual) = outcomes
        if a!=b:
            i = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
            raise ValueError(f"{name} at macroblock {i}: {a[i:i+1]} vs {b[i:i+1]}")
        if actual!=expected:
            raise ValueError(f"{name} emitted different encoded packets")
        counts.update(int(row.split()[0]) for row in a)
        streams += 1
        total += len(actual)
    print(f"{counts[0]} prepass, {counts[1]} P and {counts[2]} B macroblock decisions matched "
          f"across {streams} encodes and {total:,} output bytes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("vive",type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check((args.stock.resolve(),args.vive.resolve()),Path(tmp))
