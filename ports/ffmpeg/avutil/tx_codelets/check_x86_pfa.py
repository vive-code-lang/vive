"""Compare selected public AVX2 PFA FFTs, frame bytes, maps and floating exceptions."""
import argparse
from contextlib import ExitStack
from itertools import product
import struct
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", help="x86_pfa_probe linked to stock libavutil")
    parser.add_argument("vive", help="the same probe linked to the checked build")
    args = parser.parse_args()
    cases = product((15, 60, 120, 240, 480), (0, 1), (-16, -8, 8, 16),
                    (0, 1, 2), (0, 1, 2, 3), (0, 1), (0, 1, 2))
    count = 0
    with ExitStack() as stack:
        pair = [stack.enter_context(subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                for exe in (args.stock, args.vive)]
        try:
            for case in cases:
                records = []
                for proc in pair:
                    proc.stdin.write((" ".join(map(str, case)) + "\n").encode())
                    proc.stdin.flush()
                    size = struct.unpack("=Q", proc.stdout.read(8))[0]
                    records.append(proc.stdout.read(size))
                if records[0] != records[1]:
                    raise ValueError(f"public AVX2 FFT differs at {case}")
                count += 1
        finally:
            for proc in pair:
                proc.stdin.close()
        statuses = [proc.wait() for proc in pair]
        if any(statuses):
            raise RuntimeError("the AVX2 public probe failed")
    print(f"{count} selected public FFTs matched their stock maps, backing bytes and MXCSR flags")


if __name__ == "__main__":
    main()
