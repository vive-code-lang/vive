"""Compare the installed spatial predictors for every consumer against pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def check(stock, candidate):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "codec-prediction-client",
                    f"STOCK_SOURCE={stock / 'src'}"], cwd=candidate, check=True)
    subprocess.run([candidate / "codec-prediction-client"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve())
