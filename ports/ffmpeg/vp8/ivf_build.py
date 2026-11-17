"""Build the stock or checked IVF muxer/demuxer in FFmpeg 8.1.1."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from avutil.local_exports import archive_exports
from vp8.native_build import CACHE, HERE, ROOT, prepare

DEMUX = ("ivf_input_probe", "ivf_input_header", "ivf_input_packet")
MUX = ("ivf_output_init", "ivf_output_header", "ivf_output_packet", "ivf_output_trailer")
NAMES = DEMUX + MUX
FLAGS = (
    "--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
    "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
    "--enable-demuxer=ivf,rawvideo", "--enable-muxer=ivf,rawvideo,framemd5",
    "--enable-decoder=vp8,vp9,av1,rawvideo", "--enable-encoder=rawvideo,pcm_s16le",
    "--enable-parser=vp8,vp9,av1", "--enable-bsf=vp9_superframe,av1_metadata",
    "--enable-filter=format,scale,null",
)


def library(link, native, cc, runtime=None, source=HERE):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "ivf_vive.h", link / "ivf_vive.h")
    callbacks = source / "ivf_callbacks.vive"
    return archive_exports(link, native, runtime or ROOT / "core/runtime", cc, "ivf_vive.h",
                           "libvive_ivf.a", ((callbacks, NAMES, (callbacks,)),))


def build(out, archive, native, cc, runtime, jobs, stock=False):
    mode = "stock" if stock else "vive"
    src, target, link = out / ("src-" + mode), out / mode, out / "link"
    out.mkdir(parents=True, exist_ok=True)
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    flags = [*FLAGS, "--cc=" + cc]
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    if not stock:
        patch = HERE / "ivf.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        library(link, native, cc, runtime)
        flags += ["--enable-version3", "--enable-libvive-ivf",
                  f"--extra-cflags=-I{HERE}", f"--extra-ldflags=-L{link}"]
        for name in ("ivfdec.c", "ivfenc.c"):
            (src / "libavformat" / name).touch()
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    cli.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    cli.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    cli.add_argument("-j", type=int, default=2)
    cli.add_argument("--stock", action="store_true")
    a = cli.parse_args()
    print(build(a.out.resolve(), a.archive.resolve(), a.native_c.resolve(), a.cc,
                a.runtime.resolve(), a.j, a.stock))
