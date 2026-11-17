"""Run stock libavutil and the registered Surface table on identical native spans."""
import argparse
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.packages.fixed_dsp import library


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="pinned FFmpeg source")
    parser.add_argument("--build", type=Path, required=True, help="configured stock static FFmpeg build")
    parser.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--local-exports", action="store_true")
    args = parser.parse_args()
    source, build = args.source.resolve(), args.build.resolve()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        unit = work / "libavutil/fixed_dsp.c"
        unit.parent.mkdir()
        shutil.copyfile(source / "libavutil/fixed_dsp.c", unit)
        subprocess.run(["git", "apply", "--include=libavutil/fixed_dsp.c", HERE / "ffmpeg.patch"],
                       cwd=work, check=True)
        archive = library(work, args.core / ".lake/build/bin/nativeC", args.cc,
                          args.core / "runtime", local_exports=args.local_exports)
        includes = ["-I" + str(p) for p in [work, build, source, source / "libavutil"]]
        common = [args.cc, "-O2", "-std=c11", *includes]
        obj = work / "fixed_dsp.o"
        subprocess.run([*common, "-DCONFIG_LIBVIVE_FIXED_DSP=1",
                        "-Davpriv_alloc_fixed_dsp=checked_fixed_dsp", "-c", unit, "-o", obj],
                       check=True)
        # Retain the platform libraries selected by the original configure.
        config = (build / "ffbuild/config.mak").read_text().splitlines()
        libs = next((shlex.split(s.partition("=")[2]) for s in config
                     if s.startswith("EXTRALIBS-avutil=")), ["-lm"])
        exe = work / "check"
        subprocess.run([*common, HERE / "check.c", obj, archive, build / "libavutil/libavutil.a",
                        *libs, "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
