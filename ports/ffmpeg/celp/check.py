"""Compare the registered speech filters with a separately compiled copy of the pinned C implementation."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FUNCTIONS = ("convolve_circ", "circ_addf", "lp_synthesis_filter", "lp_synthesis_filterf",
             "lp_zero_synthesis_filterf", "filter_init", "filter_init_mips")


def flags(build):
    src = (build / "src").resolve()
    cfg = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
               if "=" in line and not line.startswith("#"))
    cpp = shlex.split(cfg["CPPFLAGS"].replace("$(SRC_PATH)", str(src)))
    return src, cfg, [*cpp, *shlex.split(cfg["CFLAGS"]), "-I", build, "-I", src]


def compare(stock, checked, work, cc, runner):
    src, cfg, cflags = flags(stock)
    cases = ["fixed", "pole", "fir"]
    sources = [src / "libavcodec/celp_filters.c"]
    if "#define HAVE_MIPSFPU 1" in (stock / "config.h").read_text().splitlines():
        sources.append(src / "libavcodec/mips/celp_filters_mips.c")
        cases.append("mips")
    names = [f"-Dff_celp_{name}=stock_celp_{name}" for name in FUNCTIONS]
    references = []
    for source in sources:
        obj = work / (source.stem + ".o")
        subprocess.run([*shlex.split(cc or cfg["CC"]), *cflags, *names, "-c", source,
                        "-o", obj], check=True)
        references.append(obj)
    _, cfg, cflags = flags(checked)
    libs = [checked / "libavcodec/libavcodec.a", checked / "libavutil/libavutil.a",
            *shlex.split(cfg["LDFLAGS"]), *shlex.split(cfg["EXTRALIBS-avcodec"]),
            *shlex.split(cfg["EXTRALIBS-avutil"])]
    failed = []
    for name in cases:
        exe = work / name
        subprocess.run([*shlex.split(cc or cfg["CC"]), *cflags, HERE / ("check_" + name + ".c"),
                        *references, *libs, "-o", exe], check=True)
        result = subprocess.run([*shlex.split(runner), exe])
        if result.returncode:
            failed.append((name, result.returncode))
    if failed:
        raise SystemExit(f"Speech-filter comparisons failed: {failed}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--candidate", type=Path, required=True)
    cli.add_argument("--cc", help="C compiler command; defaults to each FFmpeg build's compiler")
    cli.add_argument("--runner", default="", help="optional command for a cross-built executable")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        compare(args.stock.resolve(), args.candidate.resolve(), Path(directory), args.cc, args.runner)
