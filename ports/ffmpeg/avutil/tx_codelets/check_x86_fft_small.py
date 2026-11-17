"""Compare the checked two-, four- and eight-point FFTs with native SSE and AVX."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources


def check(stock, generated, scratch, runtime):
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    exe = scratch / "x86_small_probe"
    subprocess.run([*shlex.split(config["CC"]), "-std=c17", "-D_GNU_SOURCE", "-O2", "-fno-math-errno",
                    "-fno-signed-zeros", "-I", stock, "-I", (stock / "src").resolve(), "-I", runtime,
                    HERE / "x86_fft_small_probe.c", generated / "tx_fft_x86_fixed.c",
                    stock / "libavutil/libavutil.a", *shlex.split(config["EXTRALIBS-avutil"]), "-o", exe], check=True)
    subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--generated", type=Path, help="reuse previously emitted checked C")
    parser.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-x86-fft-") as tmp:
        scratch = Path(tmp)
        generated = args.generated.resolve() if args.generated else scratch / "emit"
        if not args.generated:
            modules = ("x86_fft_kernel.vive", "x86_fft_numeric.vive", "numeric.vive")
            grants = [arg for module in modules for arg in ("--trust-foreign-module", HERE / module)]
            export_sources(args.native_c.resolve(), generated, [(HERE / modules[0], ("tx_fft_x86_fixed",))], grants=grants)
        check(args.stock.resolve(), generated, scratch, args.runtime.resolve())
