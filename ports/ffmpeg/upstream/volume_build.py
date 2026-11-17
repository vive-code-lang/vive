"""Build the registered FFmpeg volume filter or its stock control."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(HERE))
from build import CACHE, prepare
sys.path.insert(0, str(PORT))
from avutil.local_exports import archive_exports

OUT = CACHE / "vive-volume-substitution"
MODULE = PORT / "avfilter/volume"
CONTROL_ROOTS = ("volume_formats", "volume_init_expr", "volume_configure", "volume_command", "volume_control_frame")
VOLUME_ROOTS = ("volume_plane", "volume_frame", *CONTROL_ROOTS)
PCM = "pcm_u8,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le"
BASE = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
        "--disable-network", "--disable-ffprobe", "--disable-ffplay", "--enable-ffmpeg", "--enable-protocol=file,pipe",
        "--enable-demuxer=" + PCM + ",wav", "--enable-muxer=" + PCM + ",wav,framecrc",
        "--enable-decoder=" + PCM, "--enable-encoder=" + PCM,
        "--enable-filter=volume,aformat,aresample,asetnsamples,ashowinfo,asplit,anull,asendcmd"]


def library(link, compiler, cc, volume_source):
    headers = link / "avfilter/volume"
    headers.mkdir(parents=True, exist_ok=True)
    for name in ("control.h", "control_adapter.h", "volume_adapter.h"):
        shutil.copyfile(MODULE / name, headers / name)
    shutil.copyfile(HERE / "volume_vive.h", link / "volume_vive.h")
    real32, real64 = (CORE / "std" / f"ambient_f{size}.vive" for size in (32, 64))
    control = MODULE / "control.vive"
    conversion = CORE / "std/native/float_to_int.vive"
    roots = [(volume_source, ("volume_s16le", "volume_plane"), (real32, real64)),
             (MODULE / "frame.vive", ("volume_frame",), (MODULE / "frame.vive", real64)),
             (control, CONTROL_ROOTS, (control, real32, real64, conversion))]
    return archive_exports(link, compiler, CORE / "runtime", cc, "volume_vive.h",
                           "libvive_volume.a", roots, flags=("-O3", "-fno-fast-math"),
                           asm_modules={control: (conversion,)})


def build(out, archive, mode, compiler, cc, jobs, volume_source, fate=False):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    flags = [*BASE, f"--cc={cc}"]
    if fate:
        flags += ["--enable-filter=aperms", "--enable-encoder=rawvideo", "--enable-protocol=md5"]
    if mode == "vive":
        link = out / "link"
        library(link, compiler, cc, volume_source)
        patch = HERE / "volume.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavfilter/af_volume.c").touch()
        flags += ["--enable-version3", "--enable-libvive-volume", f"--extra-cflags=-I{link}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg"], cwd=target, env=env, check=True)
    return target / "ffmpeg"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    parser.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--volume-source", type=Path, default=PORT / "volume.vive",
                        help="select a captured source revision for a matched comparison")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("-j", type=int, default=8)
    parser.add_argument("--fate", action="store_true", help="enable the aperms filter used by upstream FATE")
    opts = parser.parse_args()
    for mode in (("stock", "vive") if opts.mode == "both" else [opts.mode]):
        print(build(opts.out.resolve(), opts.archive.resolve(), mode, opts.native_c.resolve(),
                    opts.cc, opts.j, opts.volume_source.resolve(), opts.fate))
