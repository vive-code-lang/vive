"""Compare the public AVX2 inverse MDCT against the same registered FFmpeg transform."""
import argparse
from collections import Counter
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
    lengths = (16, 18, 24, 30, 32, 60, 64, 120, 128, 240, 256, 480, 512, 960, 1024, 1920)
    for n, step, rounding, pattern in product(lengths, (4, 5, 8, 20, -4, -7, -12), range(16), range(3)):
        yield n, step, (n + pattern + rounding) % 3, rounding, pattern, 0
    for n in lengths:
        yield n, 4, 1, 0, 0, 1


def compare_wide(stock, vive):
    results = Counter()
    for pitch in (0x10000005, -0x10000005, 0x20000004, -0x20000004):
        def run(exe, step):
            return subprocess.run([exe, "wide", str(step)], capture_output=True)
        # An ordinary gathered input has the same FMA operand order as a wide one.
        control = run(stock, 8 if pitch > 0 else -8)
        actual = run(vive, pitch)
        if control.returncode == 77 or actual.returncode == 77:
            results["wide_unavailable"] += 1
            continue
        if control.returncode or actual.returncode or actual.stdout != control.stdout:
            raise ValueError(f"wide MDCT differs at byte stride {pitch}: {control.returncode}, {actual.returncode}")
        results["wide"] += 1
        original = run(stock, pitch)
        if original.returncode < 0:
            results["stock_wide_faults"] += 1
        elif original.returncode or original.stdout != control.stdout:
            results["stock_wide_differences"] += 1
    return results


def compare(stock, vive):
    counts = Counter()
    children = Counter()
    for mode in range(3):
        with ExitStack() as pool:
            arms = [pool.enter_context(subprocess.Popen([exe, str(mode)], stdin=subprocess.PIPE,
                                                        stdout=subprocess.PIPE)) for exe in (stock, vive)]
            try:
                for case in cases():
                    request = (" ".join(map(str, case)) + "\n").encode()
                    records = []
                    for process in arms:
                        process.stdin.write(request)
                        process.stdin.flush()
                        header = process.stdout.read(8)
                        if len(header) != 8:
                            raise RuntimeError(f"{process.args} exited {process.poll()} for {case}")
                        status, chosen = struct.unpack("=ii", header)
                        size = 72 + 16*case[0] if chosen else 0
                        data = process.stdout.read(size)
                        if len(data) != size:
                            raise RuntimeError(f"{process.args} returned {len(data)} of {size} bytes for {case}")
                        if chosen:
                            changed, = struct.unpack("=I", data[:4])
                            if process == arms[0] and changed:
                                counts["stock_changed_padding"] += 1
                            if process == arms[1] and changed:
                                raise ValueError(f"Vive changed {changed} bytes outside the output for {case}")
                            data = data[4:]
                        records.append((status, chosen, data))
                    if records[0] != records[1]:
                        a, b = (record[2] for record in records)
                        i = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                        raise ValueError(f"{case}, CPU mode {mode}, byte {i}, stock {a[i:i+8].hex()}, Vive {b[i:i+8].hex()}")
                    status, chosen, data = records[0]
                    counts["selected" if chosen else "refused" if status < 0 else "other_codelet"] += 1
                    if chosen:
                        children[data[:64].split(b"\0", 1)[0].decode()] += 1
            finally:
                for process in arms:
                    process.stdin.close()
            for process in arms:
                if process.wait():
                    raise subprocess.CalledProcessError(process.returncode, process.args)
    return {**counts, **compare_wide(stock, vive), "children": dict(children)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-mdct-x86-") as tmp:
        exes = [build_test_client(root.resolve(), HERE / "mdct_x86_probe.c", Path(tmp)/name)
                for name, root in (("stock", args.stock), ("vive", args.vive))]
        availability = [subprocess.run([exe, "0"], input=b"").returncode for exe in exes]
        if availability == [77, 77]:
            print(json.dumps({"selected": 0, "reason": "x86-64 AVX2 is unavailable"}))
        elif availability != [0, 0]:
            raise RuntimeError(f"stock and candidate availability differ: {availability}")
        else:
            print(json.dumps(compare(*exes)))
