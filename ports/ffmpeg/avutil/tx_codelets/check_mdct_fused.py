"""Compare AVX2 inverse MDCT pre/post rotations with the stock Linux x86-64 codelet."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

NAMES = ("tx_fft_mdct_fused_pre", "tx_fft_mdct_fused_post")


def compare(stock, generated, scratch, runtime):
    target = "libavutil/tx_float.o"
    recipe = subprocess.check_output(["make", "-snW", "src/libavutil/tx_float.c", "V=1", target],
                                     cwd=stock, text=True).splitlines()
    compile_probe = shlex.split(next(line for line in recipe if f" -o {target} " in line))
    cc = compile_probe[0]
    flags = [arg for arg in compile_probe if arg.startswith(("-ffp-", "-fno-math", "-fno-signed-zero",
                                                              "-march=", "-mcpu=", "-msse", "-mavx", "-mfma"))]
    probe = scratch / "mdct_fused_probe.o"
    compile_probe[1:1] = ["-DTX_FLOAT", "-Isrc", "-Isrc/libavutil"]
    compile_probe[compile_probe.index("-o") + 1] = probe
    compile_probe[compile_probe.index("-MF") + 1] = probe.with_suffix(".d")
    compile_probe[-1] = HERE / "mdct_fused_probe.c"
    subprocess.run(compile_probe, cwd=stock, check=True)
    objects = []
    for name in NAMES:
        obj = scratch / (name + ".o")
        subprocess.run([cc, "-std=c11", "-O2", "-fPIC", *flags, "-I", runtime, "-c",
                        generated / (name + ".c"), "-o", obj], cwd=stock, check=True)
        objects.append(obj)
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    program = scratch / "mdct_fused_probe"
    subprocess.run([cc, "-o", program, probe, *objects, stock / "libavutil/libavutil.a",
                    *shlex.split(config["EXTRALIBS-avutil"])], cwd=stock, check=True)
    return subprocess.run([program]).returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    parser.add_argument("--generated", type=Path, help="reuse existing checked C exports")
    args = parser.parse_args()
    scratch = args.scratch.resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    generated = args.generated.resolve() if args.generated else scratch / "emit"
    if not args.generated:
        source = HERE / "mdct_fused.vive"
        export_sources(args.native_c.resolve(), generated, [(source, NAMES)],
                       grants=["--trust-foreign-module", HERE / "x86_fft_numeric.vive",
                               "--trust-foreign-module", HERE / "numeric.vive"])
    sys.exit(compare(args.stock.resolve(), generated, scratch, args.runtime.resolve()))
