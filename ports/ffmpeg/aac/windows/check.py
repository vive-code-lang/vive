"""Check every AAC synthesis-window transition against FFmpeg's registered DSP workers."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def check(stock, vive, out):
    out.mkdir(exist_ok=True, parents=True)
    runs = []
    for tag, product in (("stock", stock), ("vive", vive)):
        exe = compile_client(product, HERE / "client.c", out / tag, flags=("-std=c17",))
        runs.append(subprocess.check_output([exe]))
    if runs[0] != runs[1]:
        for tag, data in zip(("stock", "vive"), runs):
            (out / (tag + ".bin")).write_bytes(data)
        first = next(i for i, (a, b) in enumerate(zip(*runs)) if a != b)
        raise ValueError(f"first different synthesis byte {first}")
    print(f"768 window transitions and 12 clipping contexts matched {len(runs[0])} bytes of samples and state")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "out"):
        p.add_argument("--" + arg, type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve(), a.out.resolve())
