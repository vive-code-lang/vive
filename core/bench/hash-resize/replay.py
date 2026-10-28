"""Replay the original retained-capacity hash resize measurements."""
import argparse
import json
from itertools import product
from pathlib import Path

from measure import KINDS, MODES, SIZES, LAYOUTS, model
from paired_replay import replay


def reconstruct(path):
    return replay(path, "resize", set(product(KINDS, SIZES, MODES, LAYOUTS)), 809417,
                  lambda kind, n, mode: model(kind, n, mode)[0])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data", type=Path, nargs="?", default=Path(__file__).with_name("results"))
    data = ap.parse_args().data
    report = reconstruct(data)
    if (data / "qualification.json").is_file():
        saved = json.loads((data / "qualification.json").read_text())
        assert all(saved[k] == v for k, v in report.items())
    print(json.dumps(report, indent=2))
