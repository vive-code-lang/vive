"""Compare every initialized coefficient in AAC's canonical tables and synthesis windows."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def check(stock, checked, out):
    out.mkdir(parents=True, exist_ok=True)
    clients = []
    for arm, build in (("stock", stock), ("checked", checked)):
        spec = next(line.split('"')[1] for line in (build / "config.h").read_text().splitlines()
                    if line.startswith("#define FFMPEG_CONFIGURATION "))
        flags = [flag for arg in shlex.split(spec) if arg.startswith("--extra-cflags=")
                 for flag in shlex.split(arg.partition("=")[2])]
        clients.append(compile_client(build, HERE / "client.c", out / arm, flags=("-I.", *flags)))
    size = 0
    for mode in range(4):
        traces = [subprocess.check_output([client, str(mode)]) for client in clients]
        if traces[0] != traces[1]:
            for name, data in zip(("stock", "checked"), traces):
                (out / f"{name}-{mode}.bin").write_bytes(data)
            index = next(i for i, (a, b) in enumerate(zip(*traces)) if a != b)
            raise ValueError(f"coefficient difference at byte {index} in rounding mode {mode}")
        size += len(traces[0])
    print(f"all four rounding modes matched {size} bytes of AAC tables and synthesis windows")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve(), a.out.resolve())
