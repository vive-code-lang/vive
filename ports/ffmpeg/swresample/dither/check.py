"""Compare the pinned libswresample routines and their registered Surface replacements."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swresample.dither.build import ROOTS, compile_exports, install

SWRI = ("get_dither", "dither_init", "noise_shaping_int16", "noise_shaping_int32",
        "noise_shaping_float", "noise_shaping_double")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, required=True, help="pinned FFmpeg stock sources")
    cli.add_argument("--stock", type=Path, required=True, help="configured FFmpeg static build")
    core = HERE.parents[3] / "core"
    cli.add_argument("--native", type=Path, default=core / ".lake/build/bin/nativeC")
    cli.add_argument("--runtime", type=Path, default=core / "runtime")
    cli.add_argument("--exports", type=Path, help="cross-qualify C already exported by nativeC")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--cc", default="cc")
    args = cli.parse_args()
    src, stock, out = args.source.resolve(), args.stock.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.exports:
        sources = [args.exports.resolve() / (name + ".c") for names in ROOTS.values() for name in names]
        objects = compile_exports(out, args.runtime.resolve(), args.cc, sources)
    else:
        objects = install(out, args.native.resolve(), args.runtime.resolve(), args.cc)
    with tempfile.TemporaryDirectory(dir=out) as temp:
        staging = Path(temp)
        destination = staging / "libswresample/dither.c"
        destination.parent.mkdir()
        destination.write_bytes((src / "libswresample/dither.c").read_bytes())
        subprocess.run(["git", "apply", HERE / "ffmpeg.patch"], cwd=staging, check=True)
        config = staging / "config_dither.h"
        config.write_text('#include "config.h"\n#undef CONFIG_LIBVIVE_SWR\n#define CONFIG_LIBVIVE_SWR 1\n')
        flags = [args.cc, "-std=c17", "-O3", "-fno-math-errno", "-fno-signed-zeros",
                 "-I", stock, "-I", src, "-I", src / "libswresample", "-I", HERE.parent]
        adapter = out / "dither_checked.o"
        rename = [f"-Dswri_{name}=checked_{name}" for name in SWRI]
        subprocess.run([*flags, "-include", config, *rename, "-c", destination, "-o", adapter], check=True)
        probe = out / "differential"
        entries = (stock / "ffbuild/config.mak").read_text().splitlines()
        libraries = [stock / f"lib{name}/lib{name}.a" for name in ("swresample", "avutil")]
        for name in ("swresample", "avutil"):
            settings = next(line for line in entries if line.startswith(f"EXTRALIBS-{name}="))
            libraries.extend(shlex.split(settings.split("=", 1)[1]))
        subprocess.run([*flags, HERE / "differential.c", adapter, *objects, *libraries, "-o", probe], check=True)
        subprocess.run([probe], check=True)
        subprocess.run([*flags, "-include", config, "-c", destination, "-o", adapter], check=True)
        streams = []
        for name, implementations in [("stock", []), ("surface", [adapter, *objects])]:
            command = out / ("public-" + name)
            subprocess.run([*flags, HERE / "public.c", *implementations, *libraries, "-o", command], check=True)
            streams.append(subprocess.run([command], check=True, stdout=subprocess.PIPE).stdout)
        if streams[0] != streams[1]:
            raise ValueError("swr_convert output, sample counts or delays differ")
        print(f"30 public swr_convert streams match across methods and rates ({len(streams[0])} bytes)")


if __name__ == "__main__":
    main()
