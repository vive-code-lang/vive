"""Compare extension bit positions, dynamic-range metadata and encoder delay with FFmpeg."""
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
        exe = compile_client(build, HERE / "client.c", out / name, flags=("-std=c17", *flags))
        traces.append(subprocess.run([exe], check=True, capture_output=True).stdout)
    if traces[0] != traces[1]:
        for tag, trace in zip(("stock", "vive"), traces):
            (out / (tag + ".bin")).write_bytes(trace)
        raise ValueError("AAC extension fields, consumed bits or encoder delay differ")
    print(f"4096 AAC extension records matched {len(traces[0])} bytes of decoder state")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.out.resolve())
