"""Compare the naive MDCT roots and MDCT coefficient tables with configured FFmpeg."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

FORMATS = (("float", "f32"), ("double", "f64"), ("int32", "q31"))
FAMILIES = ("naive_init", "naive_fwd", "naive_inv", "exp")


def roots(kind):
    return [f"tx_fft_mdct_{op}_{kind}" for op in FAMILIES]


def compare(stock, generated, scratch, runtime, row):
    name, kind = row
    target = f"libavutil/tx_{name}.o"
    recipe = subprocess.check_output(["make", "-snW", f"src/libavutil/tx_{name}.c", "V=1", target],
                                     cwd=stock, text=True).splitlines()
    cc = shlex.split(next(line for line in recipe if f" -o {target} " in line))
    source = HERE / "mdct_naive_probe.c"
    probe = scratch / f"{kind}-probe.o"
    cc[1:1] = ["-DTX_" + name.upper(), "-Isrc", "-Isrc/libavutil", "-I" + str(HERE)]
    cc[cc.index("-o") + 1] = probe
    cc[cc.index("-MF") + 1] = probe.with_suffix(".d")
    cc[-1] = source
    subprocess.run(cc, cwd=stock, check=True)
    flags = [arg for arg in cc if str(arg).startswith(("-ffp-", "-fno-math", "-fno-signed-zero", "-mfma",
                                                  "-march=", "-mcpu=", "-mavx", "-msse", "-mmacosx"))]
    objects = []
    for root in roots(kind):
        obj = scratch / (root + ".o")
        subprocess.run([cc[0], "-std=c11", "-O2", "-fPIC", *flags, "-I", runtime, "-c",
                        generated / (root + ".c"), "-o", obj], cwd=stock, check=True)
        objects.append(obj)
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    program = scratch / f"{kind}-check"
    subprocess.run([cc[0], "-o", program, probe, *objects, stock / "libavutil/libavutil.a",
                    *shlex.split(config["EXTRALIBS-avutil"])], cwd=stock, check=True)
    run = subprocess.run([program], capture_output=True, text=True)
    print(f"{kind} exit {run.returncode}\n{run.stdout}{run.stderr}", flush=True)
    return run.returncode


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
        std = args.runtime.resolve().parent / "std"
        modules = [HERE / "mdct_naive.vive", HERE / "numeric.vive", HERE / "twiddle.vive",
                   std / "ambient_f32.vive", std / "ambient_f64.vive", std / "native/float_to_int.vive"]
        names = [root for _, kind in FORMATS for root in roots(kind)]
        grants = [v for path in modules for v in ("--trust-foreign-module", path)]
        grants.extend(("--trust-asm-module", modules[-1]))
        export_sources(args.native_c.resolve(), generated, [(modules[0], names)],
                       grants=grants)
    with ThreadPoolExecutor() as pool:
        results = list(pool.map(lambda row: compare(args.stock.resolve(), generated, scratch,
                                                     args.runtime.resolve(), row), FORMATS))
    sys.exit(any(results))
