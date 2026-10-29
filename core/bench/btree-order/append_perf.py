"""Build paired ordered-map and set append workloads against Rust and C++."""
from pathlib import Path
import sys

from bulk_perf import build


shapes = {
    "empty": (0, 0, 0),
    "source-empty": (16384, 0, 0),
    "destination-empty": (0, 16384, 0),
    "small": (32, 16, 0),
    "interleaved": (16384, 16384, 0),
    "equal": (16384, 16384, 1),
    "separate": (16384, 16384, 2),
    "quarter-overlap": (16384, 4096, 3),
    "one-source": (65536, 1, 1),
}

def digest(n, m, shape, which):
    items = {2*i: 2*i+2000000 for i in range(n)}
    for i in range(m):
        key = (2*i+1, 2*i, 2*(n+i), 4*i)[shape]
        items[key] = key+3000000
    h = 7
    for k, v in sorted(items.items()):
        h = (33*h+k) % 2**64
        if not which:
            h = (33*h+v) % 2**64
    return (33*h+0xfeed) % 2**64

if __name__ == "__main__":
    issuer, out = map(Path, sys.argv[1:])
    build(issuer, out, "append", shapes, digest, "ordered-append", 88031,
          "Append the source collection, keeping its pair on an equal key. Build, ordered reads of both results and settlement are outside the timed interval.")
