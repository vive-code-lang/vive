"""Compare VVC SPS derivation and cache admission with the pinned implementation."""
import argparse
from pathlib import Path
import subprocess

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    build = args.candidate.resolve()
    subprocess.run(["make", "-f", "Makefile", "-f", Path(__file__).with_name("probe.mk").resolve(),
                    "vvc-derived-sps-probe", f"STOCK_SOURCE={args.stock.resolve() / 'src'}"],
                   cwd=build, check=True)
    subprocess.run([build / "vvc-derived-sps-probe"], check=True)
