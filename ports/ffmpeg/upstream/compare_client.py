"""Link a C client to two FFmpeg builds and compare its binary transcript."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from .avcodec_client import compile_client


def compare(source, stock, vive, args=()):
    outputs = []
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "client"
        for build in (stock, vive):
            compile_client(build, source, exe)
            outputs.append(subprocess.check_output([exe, *args]))
    a, b = outputs
    if not a or a != b:
        at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{source}: {len(a)}/{len(b)} bytes, first difference at {at}, "
                         f"{a[at:at+12].hex()}/{b[at:at+12].hex()}")
    print(f"{source}: {len(a):,} identical bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "stock", "vive"):
        p.add_argument(arg, type=Path)
    p.add_argument("args", nargs=argparse.REMAINDER)
    opts = p.parse_args()
    compare(opts.source, opts.stock, opts.vive, opts.args)
