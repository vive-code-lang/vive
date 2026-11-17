"""Compare USAC complex prediction, history and floating-point flags under all four rounding modes."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def check(stock, vive, out):
    out.mkdir(exist_ok=True, parents=True)
    traces = []
    for name, build in (("stock", stock), ("vive", vive)):
        configuration = next(line for line in (build / "config.h").read_text().splitlines()
                             if line.startswith("#define FFMPEG_CONFIGURATION "))
        args = shlex.split(configuration.split('"', 1)[1].rsplit('"', 1)[0])
        flags = [field for arg in args if arg.startswith("--extra-cflags=")
                 for field in shlex.split(arg.partition("=")[2])]
        exe = compile_client(build, HERE / "complex_client.c", out / name, flags=("-I.", "-std=c17", "-O3", *flags))
        traces.append(subprocess.run([exe], check=True, capture_output=True).stdout)
    if traces[0] != traces[1]:
        for tag, trace in zip(("stock", "vive"), traces):
            (out / (tag + ".bin")).write_bytes(trace)
        raise ValueError("USAC complex coefficients, bit positions or floating-point exceptions differ")
    print(f"2048 USAC complex prediction packets matched {len(traces[0])} bytes of decoder state")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.out.resolve())
