"""Build the checked split and the Rust and C++ ordered-container controls."""
from pathlib import Path
import sys

from bulk_perf import build


shapes = {
    "empty": (0, 0, 0),
    "small-middle": (32, 32, 0),
    "all-upper": (16384, 0, 1),
    "all-lower": (16384, 32768, 0),
    "one-lower": (16384, 2, 2),
    "half-mixed": (16384, 16384, 2),
    "quarter-large": (65536, 32768, 0),
}


def digest(n, q, _shape, which):
    h = 7
    def fold(value):
        nonlocal h
        h = (h * 33 + value) % (1 << 64)
    for upper in (False, True):
        if upper:
            fold(0xfeed)
        for k in range(1, 2*n, 2):
            if (k >= q) == upper:
                fold(k)
                if not which:
                    fold(k + 2_000_000)
    return h

if __name__ == "__main__":
    issuer, out = map(Path, sys.argv[1:])
    build(issuer, out, "split", shapes, digest, "split-off", 80741,
          "Split one ordered map or set at a borrowed key, leaving both independent trees. Setup and complete ordered readback are outside the clock.")
