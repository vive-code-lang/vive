"""Compare registered startup choices and their actual row/frame results with stock."""
import argparse
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe


def records(data):
    at = 0
    while at < len(data):
        kind, case, mode, size = struct.unpack_from("=4I", data, at)
        at += 16
        yield (kind, case, mode), data[at:at + size]
        at += size


def compare(stock, vive, policy):
    runs = [subprocess.run([exe, policy], check=True, stdout=subprocess.PIPE) for exe in (stock, vive)]
    counts = [0] * 7
    for (key, original), (other, candidate) in zip(*(records(x.stdout) for x in runs), strict=True):
        if key != other or original != candidate:
            pos = next((i for i, (a, b) in enumerate(zip(original, candidate)) if a != b), 0)
            raise ValueError(f"{policy} record {key} vs {other}, first differing byte {pos}")
        counts[key[0]] += 1
    return dict(zip(("range_selections", "range_rows", "contexts", "callback_tables", "null_context_rows",
                     "public_frame_planes"), counts[1:]))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "link"):
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    modes = ("0", "native")
    if platform.machine() in ("x86_64", "amd64"):
        modes = ("0", "sse2", "sse4.1", "avx2", "native")
    elif platform.machine() in ("aarch64", "arm64"):
        modes = ("0", "neon", "native")
    with TemporaryDirectory(prefix="vive-sws-startup-") as tmp:
        bins = [Path(tmp) / s for s in ("original", "candidate")]
        for exe, build, link in zip(bins, (args.stock, args.vive), (None, args.link)):
            probe(build.resolve(), exe, args.cc, link.resolve() if link else None, HERE / "probe.c")
        print(json.dumps({m: compare(*bins, m) for m in modes}, indent=2))
