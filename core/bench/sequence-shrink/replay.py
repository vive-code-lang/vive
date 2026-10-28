"""Reconstruct the original Vec, VecDeque and BinaryHeap shrink lifetimes."""
import argparse
from itertools import product
import json
from pathlib import Path

from measure import KINDS, LAYOUTS, MODES, SIZES, expected
from paired_replay import replay


def reconstruct(data):
    return replay(data, "shrink", set(product(KINDS, SIZES, MODES, LAYOUTS)), 809493,
                  lambda kind, n, mode: expected(kind, n, mode)[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, nargs="?", default=Path(__file__).with_name("results"))
    data = parser.parse_args().data
    result = reconstruct(data)
    if (data / "qualification.json").is_file():
        record = json.loads((data / "qualification.json").read_text())
        assert all(record[k] == v for k, v in result.items())
    print(json.dumps(result, indent=2))
