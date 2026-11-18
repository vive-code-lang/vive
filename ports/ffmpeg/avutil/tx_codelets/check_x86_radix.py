"""Compare the checked split-radix FFT with FFmpeg's Linux x86-64 AVX, FMA3 and AVX2 codelets."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

NAMES = ("tx_fft_x86_radix", "tx_fft_x86_radix_synth")


def compare(stock, scratch, generated, runtime):
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    exe = scratch / "x86_radix_probe"
    subprocess.run([config["CC"], "-std=c11", "-O2", "-fPIC", "-fno-math-errno", "-fno-signed-zeros",
                    "-I", runtime, "-I", stock, "-I", stock / "src", HERE / "x86_radix_probe.c",
                    *(generated / (name + ".c") for name in NAMES), stock / "libavutil/libavutil.a",
                    *shlex.split(config["EXTRALIBS-avutil"]), "-o", exe], check=True)
    return subprocess.run([exe]).returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    parser.add_argument("--generated", type=Path, help="reuse checked C from the port's export step")
    args = parser.parse_args()
    scratch = args.scratch.resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    generated = args.generated.resolve() if args.generated else scratch / "generated"
    if not args.generated:
        grants = [arg for name in ("x86_radix.vive", "x86_fft_numeric.vive", "numeric.vive")
                  for arg in ("--trust-foreign-module", HERE / name)]
        export_sources(args.native_c.resolve(), generated, [(HERE / "x86_radix.vive", NAMES)], grants=grants)
    sys.exit(compare(args.stock.resolve(), scratch, generated, args.runtime.resolve()))
