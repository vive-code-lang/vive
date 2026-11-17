"""Compare the checked 3/5/7/9/15-point workers with the configured FFmpeg scalar template."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

FORMATS = (("float", "f32", "TX_FLOAT"), ("double", "f64", "TX_DOUBLE"), ("int32", "q31", "TX_INT32"))


def compare(stock, generated, scratch, runtime, precision):
    name, suffix, define = precision
    target = f"libavutil/tx_{name}.o"
    commands = subprocess.check_output(["make", "-snW", f"src/libavutil/tx_{name}.c", "V=1", target],
                                       cwd=stock, text=True).splitlines()
    cc = shlex.split(next(line for line in commands if f" -o {target} " in line))
    cpp = cc.copy()
    cpp[1:1] = ["-D" + define, "-Isrc", "-Isrc/libavutil"]
    check = scratch / (name + "-check.o")
    cpp[cpp.index("-o") + 1] = check
    cpp[cpp.index("-MF") + 1] = scratch / (name + ".d")
    cpp[-1] = HERE / "factors_probe.c"
    subprocess.run(cpp, cwd=stock, check=True)
    obj = scratch / (name + "-worker.o")
    math_flags = [arg for arg in cc if arg.startswith(("-ffp-", "-fno-math", "-fno-signed-zero", "-mfma",
                                                        "-march=", "-mcpu=", "-mavx", "-msse", "-mmacosx"))]
    subprocess.run([cc[0], "-std=c11", "-O2", "-fPIC", *math_flags, "-I", runtime, "-c",
                    generated / ("tx_fft_factor_" + suffix + ".c"), "-o", obj], cwd=stock, check=True)
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    binary = scratch / (name + "-check")
    subprocess.run([cc[0], "-o", binary, check, obj, stock / "libavutil/libavutil.a",
                    *shlex.split(config["EXTRALIBS-avutil"])], cwd=stock, check=True)
    result = subprocess.run([binary], capture_output=True, text=True)
    print(f"{suffix} {result.stdout.strip()}", flush=True)
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="")
    return result.returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    parser.add_argument("--generated", type=Path, help="use existing checked C exports")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-tx-factors-") as tmp:
        scratch = Path(tmp)
        if args.generated:
            generated = args.generated.resolve()
        else:
            generated = scratch / "generated"
            names = tuple("tx_fft_factor_" + suffix for _, suffix, _ in FORMATS)
            export_sources(args.native_c.resolve(), generated, [(HERE / "factors.vive", names)],
                           grants=["--trust-foreign-module", str(HERE / "numeric.vive"),
                                   "--trust-foreign-module", str(HERE / "factor_arithmetic.vive")])
        with ThreadPoolExecutor() as pool:
            codes = list(pool.map(lambda row: compare(args.stock.resolve(), generated, scratch,
                                                       args.runtime.resolve(), row), FORMATS))
        sys.exit(max(codes))
