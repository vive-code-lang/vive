"""Compare the configured AVUtil AES entry points with the pinned library."""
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
from upstream.packages.aes import library


def check(stock, core, cc, work, local=False, sanitize=False):
    src = (stock / "src").resolve()
    unit = Path("libavutil/aes.c")
    (work / unit.parent).mkdir()
    shutil.copyfile(src / unit, work / unit)
    subprocess.run(["git", "apply", "--include=libavutil/aes.c", HERE / "ffmpeg.patch"], cwd=work, check=True)
    instrument = ["-fsanitize=undefined", "-fno-sanitize-recover=all"] if sanitize else []
    archive = library(work, core / ".lake/build/bin/nativeC", cc, core / "runtime",
                      local_exports=local, flags=instrument)
    opts = (stock / "ffbuild/config.mak").read_text().splitlines()
    deps = next(shlex.split(line.partition("=")[2]) for line in opts if line.startswith("EXTRALIBS-avutil="))
    common = [cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", *instrument,
              *["-I" + str(d) for d in (work, stock, src, src / "libavutil")]]
    exports = ["av_aes_" + entry for entry in ("size", "alloc", "init", "crypt")]
    renames = ["-D" + name + "=checked_" + name for name in exports]
    obj = work / "aes.o"
    subprocess.run([*common, *renames, "-DCONFIG_LIBVIVE_AES=1", "-c", work / unit, "-o", obj], check=True)
    link = [obj, archive, stock / "libavutil/libavutil.a", *deps]
    for name, source, flags in (("public", HERE / "public.c", []),
                                ("upstream", src / "libavutil/tests/aes.c", renames)):
        exe = work / name
        subprocess.run([*common, *flags, source, *link, "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="configured static FFmpeg build")
    parser.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--local-exports", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        check(args.stock.resolve(), args.core.resolve(), args.cc, Path(temp), args.local_exports, args.sanitize)
