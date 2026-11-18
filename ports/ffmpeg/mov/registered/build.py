"""Build registered MOV sample table and packet callbacks inside pinned FFmpeg 8.1.1."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
sys.path.insert(0, str(HERE.parents[1]))
from upstream.build import prepare
from avutil.local_exports import archive_exports

MODULES = {
    "sizes": ("mov_unpack_sizes",),
    "run_clock": ("mov_stts_run",),
    "ctts_run": ("mov_ctts_run",),
    "sync_sample": ("mov_sync_sample",),
    "packet_flags": ("mov_packet_flags",),
    "mp3_packet": ("mov_mp3_parser",),
    "handbrake": ("mov_handbrake_version",),
    "audio_group": ("mov_audio_group",),
    "lossless": ("mov_alac_config", "mov_flac_header"),
    "cover": ("mov_cover_type",),
}
NAMES = tuple(name for names in MODULES.values() for name in names)
BASE = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
        "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-version3",
        "--enable-protocol=file,pipe", "--enable-demuxer=mov,caf", "--enable-muxer=data,adts,mov,mp4,mp3,caf",
        "--enable-decoder=h264,aac,mpeg4,mp3,mp3float,pcm_*,adpcm_ima_qt,adpcm_ima_wav,alac,flac,png,mjpeg,bmp",
        "--enable-parser=h264,aac,mpeg4video,mpegaudio,flac"]


def library(link, native, cc, runtime=None, source=None):
    inc = link / "include"
    inc.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "mov_sample_sizes.h", inc / "mov_sample_sizes.h")
    modules = {stem: HERE / (stem + ".vive") for stem in MODULES}
    if source is not None:
        modules["sizes"] = source
    return archive_exports(link, native, runtime or CORE / "runtime", cc, "include/mov_sample_sizes.h",
                           "libvive_mov.a", ((modules[stem], names, ()) for stem, names in MODULES.items()))


def build(out, archive, mode, native, cc, runtime, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src = out / ("src-stock" if mode == "stock" else "src-vive")
    prepare(src, archive)
    dest = out / mode
    dest.mkdir(exist_ok=True)
    flags = [*BASE, "--cc=" + cc]
    if mode != "stock":
        env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
        patch = HERE / "ffmpeg.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        link = out / ("link-" + mode)
        source = HERE / "sizes.vive"
        if mode == "mutant":
            site = "    value = mov_size_field(src, 0, ..)?"
            text = source.read_text()
            if text.count(site) != 1:
                raise ValueError("cannot identify size decoding")
            source = dest / "mutant.vive"
            text = text.replace("import ../size_field.vive", "import " + os.path.relpath(HERE.parent / "size_field.vive", dest))
            source.write_text(text.replace(site, site + "\n    value >>= 1"))
        library(link, native, cc, runtime, source)
        (src / "libavformat/mov.c").touch()
        flags += ["--enable-libvive-mov", "--extra-cflags=-I" + str(link / "include"), "--extra-ldflags=-L" + str(link)]
    if not (dest / "config.h").exists():
        subprocess.run([src / "configure", *flags], cwd=dest, check=True)
    subprocess.run(["make", "-j" + str(jobs), "ffmpeg", "ffprobe"], cwd=dest, check=True)
    return dest


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--mode", choices=("stock", "vive", "mutant"), required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=2)
    a = p.parse_args()
    print(build(a.out.resolve(), a.archive.resolve(), a.mode, a.native_c.resolve(), a.cc, a.runtime.resolve(), a.j))
