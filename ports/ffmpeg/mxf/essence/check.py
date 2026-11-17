"""Differentially drive the registered 331M, 436M and encrypted packet readers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import compile_unit, relink


def trace(build, work):
    work.mkdir()
    obj, exe = work / "essence.o", work / "essence"
    compile_unit(build, "libavformat/mxfdec.c", HERE / "check.c", obj)
    relink(build, obj, exe, probe=True, program="ffprobe")
    return subprocess.check_output([exe])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as scratch:
        work = Path(scratch)
        stock, candidate = [trace(build.resolve(), work / name) for name, build in
                            (("stock", args.stock), ("surface", args.candidate))]
    if stock != candidate:
        rows = zip(stock.splitlines(), candidate.splitlines())
        failure = next(((a, b) for a, b in rows if a != b), ("row count", "differs"))
        raise SystemExit(f"Stock and Surface traces differ at {failure}")
    print(f"{len(stock.splitlines())} identical packet, error and AVIO cursor outcomes")
