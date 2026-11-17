"""Compare the FFT-backed MDCT's strided samples against the same stock codelet at unit stride."""
import argparse
from contextlib import ExitStack
from itertools import product
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.api_client import build_test_client


def cases():
    lengths = (2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 30, 32, 34, 38, 48, 64, 96, 126, 252, 502)
    for precision, n, inverse in product(range(3), lengths, range(2)):
        width = 8 if precision == 1 else 4
        layouts = ((width, 1, 0, 0), (2*width, 1, 1, 0), (3*width, 0, 2, 1), (5*width, 0, 1, 1),
                   (-width, 1, 2, 0), (-3*width, 0, 0, 1), (width+1, 1, 0, 1), (-width-3, 0, 1, 0))
        for step, aligned, scale, regime in layouts:
            yield precision, n, inverse, step, aligned, scale, regime


def compare(stock, vive):
    accepted = fallback = preshuffled = refused = 0
    for cpu in ("0", "1"):
        with ExitStack() as stack:
            arms = [stack.enter_context(subprocess.Popen([exe, cpu, proof], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe, proof in ((stock, "0"), (vive, "1"))]
            try:
                for case in cases():
                    precision, n, _, _, *rest = case
                    width = 8 if precision == 1 else 4
                    results = []
                    for index, process in enumerate(arms):
                        spec = (*case[:3], width, *rest) if index == 0 else case
                        process.stdin.write((" ".join(map(str, spec)) + "\n").encode())
                        process.stdin.flush()
                        head = process.stdout.read(8)
                        if len(head) != 8:
                            raise RuntimeError(f"{process.args} stopped at {spec} with {process.poll()}")
                        status, shuffled = struct.unpack("=2i", head)
                        data = process.stdout.read(n * width) if status >= 0 else b""
                        results.append((status, shuffled, data))
                    if results[0] != results[1]:
                        a, b = (r[2] for r in results)
                        off = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
                        raise ValueError(f"{case}, CPU {cpu}, byte {off}, stock {a[off:off+8].hex()}, Vive {b[off:off+8].hex()}")
                    if results[0][0] >= 0:
                        accepted += 1
                        preshuffled += results[0][1]
                        fallback += 1 - results[0][1]
                    else:
                        refused += 1
            finally:
                for process in arms:
                    process.stdin.close()
            for process in arms:
                if process.wait():
                    raise subprocess.CalledProcessError(process.returncode, process.args)
    return {"transforms": accepted, "refusals": refused, "preshuffled_children": preshuffled, "generic_children": fallback}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-mdct-fft-") as tmp:
        exes = [build_test_client(root, HERE / "mdct_fft_probe.c", Path(tmp)/label)
                for label, root in (("stock", args.stock.resolve()), ("vive", args.vive.resolve()))]
        print(json.dumps(compare(*exes)))
