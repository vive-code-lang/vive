"""Compare stock and checked VVC affine candidates and emitted motion fields."""
import argparse
from pathlib import Path
import subprocess

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    build = args.candidate.resolve()
    subprocess.run(["make", "-f", "Makefile", "-f", Path(__file__).with_name("client.mk").resolve(),
                    "vvc-affine-client", f"STOCK_SOURCE={args.stock.resolve() / 'src'}"],
                   cwd=build, check=True)
    subprocess.run([build / "vvc-affine-client"], check=True)
