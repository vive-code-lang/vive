"""Compare the active encoders' full-pixel search state against the stock native build."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import compile_unit, relink


def snapshots(build, out):
    obj, exe = out / "probe.o", out / "probe"
    compile_unit(build, "libavcodec/motion_est.c", HERE / "probe.c", obj)
    relink(build, obj, exe, probe=True)
    return subprocess.check_output([exe])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("checked_build", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        out = Path(temp)
        reference = snapshots(args.stock_build.resolve(), out)
        checked = snapshots(args.checked_build.resolve(), out)
    size = (5 + 2*64)*4
    if reference != checked:
        offset = next((i for i, (a,b) in enumerate(zip(reference,checked)) if a != b),
                      min(len(reference),len(checked)))
        raise ValueError(f"case {offset // size}, byte {offset % size}")
    assert len(reference) == 19*64*size
    print(f"{len(reference)//size} search results and cache snapshots matched")
