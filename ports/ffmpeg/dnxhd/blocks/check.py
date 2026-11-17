"""Compare all eight or twelve encoder blocks, edge buffers and component selection."""
import argparse
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(build, exe):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parents[1] / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={build / 'libavcodec/libavcodec.a'}",
                    f"CHECK_OUT={exe}", exe], cwd=build, check=True)
    return subprocess.check_output([exe])


def check(stock, candidate):
    with TemporaryDirectory(prefix="ffmpeg-dnxhd-blocks-") as tmp, ThreadPoolExecutor() as pool:
        work = Path(tmp)
        probes = [pool.submit(probe, b, work / n) for b, n in [(stock, "stock"), (candidate, "vive")]]
        a, b = (j.result() for j in probes)
    record = 12 + 12 * 128 + 3 * 512
    if a != b or len(a) != 2 * 3 * 3 * 2 * 2 * 2 * 4 * record:
        pos = next((i for i, (v, w) in enumerate(zip(a, b)) if v != w), min(len(a), len(b)))
        raise ValueError(f"macroblock {pos // record}, byte {pos % record}: {len(a)} vs {len(b)} bytes")
    print(f"{len(a) // record} macroblocks matched across {len(a)} component, block and edge-buffer bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.candidate.resolve())
