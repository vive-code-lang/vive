"""Compare VVC ALF coding-tree filters and border caches with pinned FFmpeg."""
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
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "vvc-alf-control-client",
                    f"STOCK_SOURCE={a.stock.resolve() / 'src'}"], cwd=build, check=True)
    subprocess.run([build / "vvc-alf-control-client"], check=True)
