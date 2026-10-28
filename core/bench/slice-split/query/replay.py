"""Reconstruct each resident predicate-split comparison from the original processes."""
import argparse
from itertools import product
import json
from pathlib import Path

from measure import KINDS, MODES, SEED, expected, runner
from paired_replay import replay


def reconstruct(path):
    cases = set(product(KINDS, runner.SIZES, MODES, runner.LAYOUTS))
    return replay(path, "split", cases, SEED, lambda kind, n, mode: expected(n, mode))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", type=Path, default=Path(__file__).with_name("results"))
    data = parser.parse_args().data
    report = reconstruct(data)
    if (data / "qualification.json").exists():
        saved = json.loads((data / "qualification.json").read_text())
        assert all(saved[k] == v for k, v in report.items())
    print(json.dumps(report, indent=2))
