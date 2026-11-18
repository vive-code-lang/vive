"""Compare VVC's registered parameter-set decoder against a pinned FFmpeg source tree."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("aps", "slice", "ps"))
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    build = args.candidate.resolve()
    target = "vvc-derived-" + args.family + "-client"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "derived_params.mk", target,
                    f"PARAM_TARGET={target}", f"PARAM_CLIENT={HERE}/vvc_derived_{args.family}/client.c",
                    f"STOCK_SOURCE={args.stock.resolve() / 'src'}"], cwd=build, check=True)
    subprocess.run([build / target], check=True)
