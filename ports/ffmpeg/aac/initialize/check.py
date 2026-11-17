"""Exercise AAC float, fixed and LATM initialization, including allocation refusal and retry."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def check(stock, checked, out):
    out.mkdir(exist_ok=True, parents=True)
    traces = []
    for name, build in (("stock", stock), ("checked", checked)):
        exe = compile_client(build, HERE / "client.c", out / name)
        traces.append(subprocess.check_output([exe]))
    if traces[0] != traces[1]:
        raise ValueError("AAC decoder setup, refusal or retry state differs")
    records = traces[0].splitlines()
    if len(records) != 74 or any(line.split()[2] == b"0" for line in records[:2]):
        raise RuntimeError("decoder DSP allocation did not reach the refusal branch")
    print("72 public decoder open/retry paths and both decoder DSP allocation refusals matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "out"):
        p.add_argument("--" + arg, type=Path, required=True)
    args = p.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.out.resolve())
