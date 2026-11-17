"""Compare FFmpeg's complete initialized HEVC PPS tile tables and failed allocations."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def observe(build):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-geometry-client"],
                   cwd=build, check=True)
    return subprocess.check_output([build / "hevc-geometry-client"])


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock", type=Path)
    args.add_argument("checked", type=Path)
    opts = args.parse_args()
    expected = observe(opts.stock.resolve())
    actual = observe(opts.checked.resolve())
    if actual != expected:
        offset = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b), len(expected))
        raise ValueError(f"HEVC geometry differs at byte {offset} ({len(expected)} vs {len(actual)})")
    print(f"{len(expected)} bytes of PPS mappings, allocation states, and return statuses matched")
