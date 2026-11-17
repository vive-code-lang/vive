"""Compare registered ADTS headers and cursor movement at every bit alignment."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def check(stock, vive, out):
    out.mkdir(exist_ok=True, parents=True)
    trace = []
    for tag, product in (("stock", stock), ("vive", vive)):
        exe = compile_client(product, HERE / "client.c", out / tag, flags=("-std=c17",))
        trace.append(subprocess.check_output([exe]))
    if trace[0] != trace[1]:
        for name, result in zip(("stock", "vive"), trace):
            (out / (name + ".bin")).write_bytes(result)
        first = next(i for i, (a, b) in enumerate(zip(*trace)) if a != b)
        raise ValueError(f"ADTS header result differs at record {first // 44}")
    print(f"{len(trace[0]) // 44} public, buffer and bit-reader headers matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "out"):
        p.add_argument("--" + arg, type=Path, required=True)
    args = p.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.out.resolve())
