"""Build the registered VP8 prediction and loop filters for pinned FFmpeg."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "upstream"))
from build import CACHE, prepare

NAMES = ("vp8_motion", "vp8_filter_edge", "vp8_residual_add", "vp8_scatter_dc")
FLAGS = (
    "--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
    "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
    "--enable-demuxer=ivf,image_webp_pipe,rawvideo", "--enable-muxer=rawvideo,framemd5",
    "--enable-decoder=vp8,webp,rawvideo", "--enable-encoder=rawvideo", "--enable-parser=vp8",
    "--enable-filter=format,scale,null",
)


def export_library(link, native, cc, runtime, archive_name, entries):
    link.mkdir(parents=True, exist_ok=True)
    objects = []
    for name, source in entries:
        emitted = link / (name + ".c")
        with emitted.open("w") as stream:
            subprocess.run([native, "export", source, name, "vive_" + name], stdout=stream, check=True)
        obj = emitted.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime or ROOT / "core/runtime",
                        "-c", emitted, "-o", obj], check=True)
        objects.append(obj)
    archive = link / archive_name
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def library(link, native, cc, runtime=None):
    sources = ("motion.vive", "filter.vive", "reconstruct.vive", "reconstruct.vive")
    return export_library(link, native, cc, runtime, "libvive_vp8_dsp.a",
                          ((name, HERE / source) for name, source in zip(NAMES, sources)))


def build(out, archive, native, cc, jobs, stock=False, runtime=None):
    out.mkdir(parents=True, exist_ok=True)
    mode = "stock" if stock else "vive"
    src, target, link = out / ("src-" + mode), out / mode, out / "link"
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    flags = [*FLAGS, "--cc=" + cc]
    if not stock:
        patch = HERE / "register.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        library(link, native, cc, runtime=runtime)
        flags += ["--enable-version3", "--enable-libvive-vp8-dsp",
                  "--extra-cflags=-I" + str(HERE), "--extra-ldflags=-L" + str(link)]
        (src / "libavcodec/vp8dsp.c").touch()
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    cli.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    cli.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    cli.add_argument("--stock", action="store_true")
    cli.add_argument("-j", type=int, default=2)
    a = cli.parse_args()
    print(build(a.out.resolve(), a.archive.resolve(), a.native_c.resolve(), a.cc, a.j, a.stock, a.runtime.resolve()))
