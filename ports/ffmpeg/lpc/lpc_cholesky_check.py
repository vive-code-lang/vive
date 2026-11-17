"""Compare checked weighted LPC fits with the pinned, configured FFmpeg on native or emulated CPUs."""
import argparse
from pathlib import Path
import shlex
from shutil import copyfile
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def build_and_run(args, out):
    build = args.stock.resolve()
    src = (build / "src").resolve()
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    cc = shlex.split(args.cc or config["CC"])
    pp = shlex.split(config["CPPFLAGS"].replace("$(SRC_PATH)", str(src)))
    flags = shlex.split(config["CFLAGS"])
    code = (src / "libavcodec/lpc.c").read_text()
    # Observe the existing fit on both sides of the Cholesky block. The
    # function still uses the original library's covariance and solve routines.
    entry = "int ff_lpc_calc_coefs("
    begin = "    if (lpc_type == FF_LPC_TYPE_CHOLESKY) {\n        LLSModel"
    end = "    opt_order = max_order;"
    code = code.replace(entry, "fenv_t fit_entry; int fit_flags; double before[32][32], after[32][32], reflection[32];\n" + entry)
    code = code.replace(begin, "    fegetenv(&fit_entry);\n    if (lpc_passes > 1)\n"
                        "        for (int row = 0; row < max_order; ++row) memcpy(before[row], lpc[row], (row+1)*sizeof(double));\n" + begin)
    code = code.replace(end, "    fit_flags = fetestexcept(FE_ALL_EXCEPT);\n    for (int row = 0; row < max_order; ++row)\n"
                        "        memcpy(after[row], lpc[row], (row+1)*sizeof(double));\n"
                        "    memcpy(reflection, ref, max_order*sizeof(double));\n" + end)
    code += """
void observe(const int32_t *samples, int count, int order, int passes);
void observe(const int32_t *samples, int count, int order, int passes) {
    LPCContext context = {0};
    int32_t coefs[32][32];
    int shifts[32];
    ff_lpc_calc_coefs(&context, samples, count, 1, order, 12, coefs, shifts,
                      FF_LPC_TYPE_CHOLESKY, passes, ORDER_METHOD_SEARCH, 0, 15, 0);
    ff_lpc_end(&context);
}
"""
    (out / "observer.c").write_text("#include <string.h>\n#include <fenv.h>\n" + code)
    source = out / "checked.c"
    if args.candidate_c is not None:
        # A retained export can be next to old runtime headers. Quoted
        # includes must resolve to the runtime selected by this comparison.
        copyfile(args.candidate_c, source)
    else:
        with source.open("w") as sink:
            subprocess.run([args.native, "export", HERE / "lpc_cholesky.vive", "ff_lpc_cholesky",
                            "vive_cholesky", "--trust-asm-module", HERE / "lpc_rvv.vive",
                            "--trust-foreign-module", HERE / "lpc_math.vive"], stdout=sink, check=True)
    # Native floating expressions inherit the configured library's arithmetic
    # flags. Core restores precise IEEE controls around ordinary checked ops.
    arithmetic_flags = [flag for flag in flags if not flag.startswith("-W")]
    subprocess.run([*cc, *pp, *arithmetic_flags, "-I", args.runtime, "-c", source,
                    "-o", out / "checked.o"], check=True)
    exe = out / "cholesky"
    subprocess.run([*cc, *pp, *flags, "-I", build, "-I", src, "-I", src / "libavcodec",
                    "-I", HERE, out / "observer.c", HERE / "lpc_cholesky_oracle.c", out / "checked.o",
                    build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                    *shlex.split(config.get("EXTRALIBS-avutil", "")), "-o", exe], check=True)
    directions = ["nearest", "down", "up", "zero"]
    for direction in directions if args.rounding == "all" else [args.rounding]:
        subprocess.run([*shlex.split(args.runner), exe, str(args.math_mode), str(args.cpu_flags),
                        str(directions.index(direction))], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="pinned FFmpeg build with its src symlink and static libraries")
    parser.add_argument("--native", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--candidate-c", type=Path, help="already exported vive_cholesky translation unit")
    parser.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    parser.add_argument("--cc", help="target C compiler, including any required sysroot")
    parser.add_argument("--runner", default="", help="emulator and target options, if cross-compiled")
    parser.add_argument("--math-mode", type=int, default=-1, help="override the target arithmetic selection")
    parser.add_argument("--cpu-flags", type=int, default=-1, help="override FFmpeg's CPU feature detection")
    parser.add_argument("--rounding", choices=("nearest", "down", "up", "zero", "all"), default="nearest")
    with tempfile.TemporaryDirectory() as tmp:
        build_and_run(parser.parse_args(), Path(tmp))
