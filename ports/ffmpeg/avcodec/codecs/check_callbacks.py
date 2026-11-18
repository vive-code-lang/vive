"""Exercise capability callbacks in the real codec iterator with a fixed registration order."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def executable(build, providers, out, *, registered):
    src = (build / "src").resolve()
    unit = "libavcodec/allcodecs.c"
    (out / "libavcodec").mkdir(parents=True)
    shutil.copyfile(src / unit, out / unit)
    records = ("first", "second", "stable", "encode", "explicit", "computed")
    donor = [f"extern FFCodec test_{key};" for key in records]
    donor += ["static const FFCodec *const codec_list[] = {",
              *(f"    &test_{key}," for key in records), "    NULL", "};"]
    (out / "libavcodec/codec_list.c").write_text("\n".join(donor)+"\n")
    config = (build / "config.h").read_text()
    if registered:
        subprocess.run(["git", "apply", "--include="+unit, HERE / "ffmpeg.patch"], cwd=out,
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(out.parent)}, check=True)
        config += "\n#define CONFIG_LIBVIVE_CODEC_SELECTION 1\n"
    (out / "config.h").write_text(config)
    link = client_link(build)
    obj = out / "allcodecs.o"
    includes = [value for path in (out, providers, HERE, build, src, src / "libavcodec") for value in ("-I", path)]
    subprocess.run([link[0], "-O2", "-std=c11", "-DHAVE_AV_CONFIG_H", *includes,
                    "-c", out / unit, "-o", obj], check=True)
    exe = out / "callbacks"
    link[link.index("-o")+1] = exe
    link[1:1] = ["-std=c11", "-Wno-deprecated-declarations", "-I", build, "-I", src, HERE / "callbacks.c"]
    i = link.index("-lavcodec")
    link[i:i] = [obj, *([providers / "libvive_codec_selection.a"] if registered else [])]
    subprocess.run(link, cwd=build, check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("provider_libs", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        bins = [executable(args.stock_build.resolve(), args.provider_libs.resolve(), root / kind,
                           registered=kind == "surface") for kind in ("stock","surface")]
        for mode in ([], ["single-experimental"]):
            tracks = [subprocess.check_output([tool,*mode]) for tool in bins]
            if tracks[0] != tracks[1]:
                raise SystemExit(f"callback histories differ: {tracks!r}")
        subprocess.run([bins[1],"reenter"],check=True)


if __name__ == "__main__":
    main()
