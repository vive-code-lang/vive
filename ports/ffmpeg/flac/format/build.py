"""Build the registered raw FLAC format workers and qualify them in an existing stock build."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.native_probe import recipe
from avutil.local_exports import archive_exports

MUX = tuple("flac_format_mux_" + name for name in ("init", "header", "packet", "trailer", "close"))
COMMON = ("flac_format_prefix", "flac_format_native_layout")
PICTURE = ("flac_picture_write",)
PARSE_PICTURE = ("flac_demux_picture", "flac_demux_picture_layout")
DEMUX = tuple("flac_demux_" + name for name in ("probe", "read_header", "block", "read_timestamp", "seek", "close"))
CALLERS = {"libavformat/flacenc": (*MUX, *PICTURE), "libavformat/flacenc_header": COMMON,
           "libavformat/flacdec": DEMUX, "libavformat/flac_picture": PARSE_PICTURE}
PATCHES = ("ffmpeg.patch", "demux.patch", "demux_picture.patch")


def library(out, native, cc, runtime):
    headers = out / "flac_format"
    headers.mkdir(parents=True, exist_ok=True)
    for name in ("mux_abi.h", "flac_format_mux.h", "picture_abi.h", "picture_adapter.h",
                 "demux_abi.h", "demux_host.h", "demux_picture_abi.h", "demux_picture_host.h"):
        shutil.copyfile(HERE / name, headers / name)
    groups = [(HERE / file, names, (HERE / file,)) for file, names in
              (("mux.vive", (*MUX, *COMMON)), ("picture.vive", PICTURE),
               ("demux.vive", DEMUX), ("demux_picture.vive", PARSE_PICTURE))]
    return archive_exports(out, native, runtime, cc, "flac_format/mux_abi.h",
                           "libvive_flac_format.a", groups)


def relink(stock, out, native, runtime):
    source = out / "src"
    for unit in CALLERS:
        path = source / (unit + ".c")
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(stock / "src" / (unit + ".c"), path)
    for patch in PATCHES:
        subprocess.run(["git", "apply", "--exclude=configure", HERE / patch], cwd=source,
                       env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    objects = []
    for unit, roots in CALLERS.items():
        target = unit + ".o"
        cmd = recipe(stock, "src/" + unit + ".c", target)
        if not objects:
            archive = library(out / "link", native, cmd[0], runtime)
        obj = out / Path(target).name
        cmd[1:1] = ["-DCONFIG_LIBVIVE_FLAC_FORMAT=1", "-I", out / "link", "-I", stock / "src/libavformat"]
        cmd[cmd.index("-MF") + 1] = obj.with_suffix(".d")
        cmd[cmd.index("-o") + 1] = obj
        cmd[-1] = source / (unit + ".c")
        subprocess.run(cmd, cwd=stock, check=True)
        seen = {line.split()[-1].lstrip("_") for line in subprocess.check_output(
            ["nm", "-u", obj], text=True).splitlines() if line.split()}
        wanted = {"vive_" + name for name in roots}
        if wanted - seen:
            raise RuntimeError(f"{unit} lacks {sorted(wanted - seen)}")
        objects.append(obj)
    for tool in ("ffmpeg", "ffprobe"):
        link = recipe(stock, "fftools/" + tool + ".o", tool + "_g")
        index = next(i for i, arg in enumerate(link) if arg.startswith("-lav"))
        link[link.index("-o") + 1] = out / tool
        link[index:index] = [*objects, archive]
        subprocess.run(link, cwd=stock, check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    p.add_argument("--native", type=Path)
    a = p.parse_args()
    relink(a.stock.resolve(), a.out.resolve(), a.native or a.core / ".lake/build/bin/nativeC",
           a.core / "runtime")
