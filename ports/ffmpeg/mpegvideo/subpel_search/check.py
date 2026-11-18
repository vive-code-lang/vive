"""Compare fractional-vector and macroblock scores through the native FFmpeg interface."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import compile_unit, relink


def snapshot(build):
    with TemporaryDirectory() as temp:
        obj, exe = Path(temp)/"probe.o", Path(temp)/"probe"
        compile_unit(build,"libavcodec/motion_est.c",HERE/"probe.c",obj)
        relink(build,obj,exe,probe=True)
        return subprocess.check_output([exe])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("checked_build", type=Path)
    args = parser.parse_args()
    a,b = snapshot(args.stock_build.resolve()),snapshot(args.checked_build.resolve())
    if a != b:
        pos = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y),min(len(a),len(b)))
        raise ValueError(f"case {pos//16}, field {pos%16//4}")
    assert len(a) == 2048*16
    print("2,048 fractional scores, vectors and macroblock scores matched")
