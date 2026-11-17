"""Compare private FFmpeg bidirectional search scores, vectors, and interpolated pixels."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import compile_unit, relink


def snapshot(build):
    with TemporaryDirectory() as staging:
        out = Path(staging)
        unit = out / "probe.c"
        unit.write_text(f'#include "{(build/"src/libavcodec/motion_est.c").resolve()}"\n'
                        f'#include "{HERE/"probe.c"}"\n')
        compile_unit(build,"libavcodec/motion_est.c",unit,out/"probe.o")
        relink(build,out/"probe.o",out/"probe",probe=True)
        return subprocess.check_output([out/"probe"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build",type=Path)
    parser.add_argument("checked_build",type=Path)
    args = parser.parse_args()
    a,b = snapshot(args.stock_build.resolve()),snapshot(args.checked_build.resolve())
    size = 20+16*16
    if a != b:
        at = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y),min(len(a),len(b)))
        raise ValueError(f"case {at//size}, byte {at%size}")
    assert len(a) == 640*size
    print("640 bidirectional scores, vectors and scratch blocks matched")
