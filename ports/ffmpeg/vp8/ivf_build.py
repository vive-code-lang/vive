"""Build the stock or checked IVF muxer/demuxer in FFmpeg 8.1.1."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from vp8.native_build import CACHE, HERE, ROOT, prepare, export_library

NAMES = ("ivf_probe", "ivf_stream_fields", "ivf_packet_fields", "ivf_mux_mode",
         "ivf_write_header", "ivf_write_packet", "ivf_trailer")
FLAGS = (
    "--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
    "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
    "--enable-demuxer=ivf,rawvideo", "--enable-muxer=ivf,rawvideo,framemd5",
    "--enable-decoder=vp8,vp9,av1,rawvideo", "--enable-encoder=rawvideo,pcm_s16le",
    "--enable-parser=vp8,vp9,av1", "--enable-bsf=vp9_superframe,av1_metadata",
    "--enable-filter=format,scale,null",
)


def library(link, native, cc, runtime=None):
    return export_library(link, native, cc, runtime, "libvive_ivf.a",
                          ((name, HERE / "ivf.vive") for name in NAMES))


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
