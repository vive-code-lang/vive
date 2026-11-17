"""Compare VVC partition admissibility and dual-tree mode changes with pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    a = p.parse_args()
    build = a.candidate.resolve()
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "rules.mk", "vvc-ctu-rules",
                    f"STOCK_SOURCE={a.stock.resolve() / 'src'}"], cwd=build, check=True)
    subprocess.run([build / "vvc-ctu-rules"], check=True)
