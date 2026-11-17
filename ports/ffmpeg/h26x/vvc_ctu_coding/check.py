"""Compare VVC coding modes, consumed bins and CU maps against pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    args = parser.parse_args()
    dest, core = args.candidate.resolve(), args.core.resolve()
    module = HERE / "coding.vive"
    subprocess.run([core / ".lake/build/bin/nativeC", "export-many", module, dest,
                    "vvc_cu_prediction_mode", "vive_vcu_test_prediction", "--trust-foreign-module", module], check=True)
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "vvc-coding-client",
                    f"STOCK_SOURCE={args.stock.resolve() / 'src'}", f"VIVE_RUNTIME={core / 'runtime'}"],
                   cwd=dest, check=True)
    subprocess.run([dest / "vvc-coding-client"], check=True)
