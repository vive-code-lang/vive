"""Compare LATM packet framing, ASC storage and each published failure boundary."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avcodec_client import compile_client


def check(stock, checked, out):
    out.mkdir(exist_ok=True, parents=True)
    results = []
    for name, product in (("stock", stock), ("checked", checked)):
        cfg = next(line.split('"')[1] for line in (product / "config.h").read_text().splitlines()
                   if line.startswith("#define FFMPEG_CONFIGURATION "))
        flags = [f for arg in shlex.split(cfg) if arg.startswith("--extra-cflags=")
                 for f in shlex.split(arg.partition("=")[2])]
        exe = compile_client(product, HERE / "client.c", out / name, flags=("-I.", *flags))
        results.append(subprocess.run([exe], capture_output=True, check=True))
    if results[0].stdout != results[1].stdout or results[0].stderr != results[1].stderr:
        for name, run in zip(("stock", "checked"), results):
            (out / (name + ".bin")).write_bytes(run.stdout)
        raise ValueError("LATM packet consumption, published configuration, or errors differ")
    print("4096 registered LATM decoder transport cases matched,", results[1].stderr.decode().strip())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "out"):
        p.add_argument("--" + arg, type=Path, required=True)
    args = p.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.out.resolve())
