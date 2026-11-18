"""Build pinned FFmpeg's Matroska seek callback with the checked cue lookup."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from build import prepare

CUES = ("mkv_cue_measure", "mkv_cue_next")
ROOTS = ("mkv_seek_index", *CUES, "mkv_seek_grow")

CONFIG = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
          "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
          "--enable-demuxer=matroska,pcm_s16le", "--enable-muxer=matroska,pcm_s16le,data",
          "--enable-decoder=pcm_s16le,flac,opus", "--enable-encoder=pcm_s16le,flac,opus",
          "--enable-filter=aformat,aresample,anull"]


def library(link, native, cc, runtime=None, source=None, *, cue_source=None, grow_source=None):
    include = link / "include"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("mkv_seek.h", "mkv_seek_adapter.h", "mkv_cue_adapter.h"):
        shutil.copyfile(HERE / name, include / name)
    objects = []
    for name, module in (("mkv_time_us", HERE.parent / "seek.vive"),
                         ("mkv_seek_cue", HERE.parent / "seek.vive"),
                         ("mkv_seek_packet", HERE / "mapped.vive"),
                         ("mkv_seek_index", source or HERE / "index.vive"),
                         *((root, cue_source or HERE / "cues.vive") for root in CUES),
                         ("mkv_seek_grow", grow_source or HERE / "grow.vive")):
        c = link / (name + ".c")
        cmd = [native, "export", module, name, "vive_" + name]
        if name in ("mkv_seek_index", "mkv_seek_grow"):
            cmd += ["--trust-foreign-module", module]
        with c.open("w") as dest:
            subprocess.run(cmd, stdout=dest, check=True)
        obj = c.with_suffix(".o")
        subprocess.run([cc, "-O2", "-fPIC", "-I", runtime or CORE / "runtime", "-c", c, "-o", obj], check=True)
        objects.append(obj)
    archive = link / "libvive_mkvseek.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def build(out, archive, mode, native, cc, runtime, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src, binary = out / ("src-" + mode), out / mode
    prepare(src, archive)
    binary.mkdir(exist_ok=True)
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    flags = [*CONFIG, "--cc=" + cc]
    if mode == "vive":
        link = out / "link"
        library(link, native, cc, runtime)
        patch = HERE / "registered.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavformat/matroskadec.c").touch()
        flags += ["--enable-version3", "--enable-libvive-mkvseek", "--extra-cflags=-I" + str(link / "include"),
                  "--extra-ldflags=-L" + str(link)]
    if not (binary / "config.h").exists():
        subprocess.run([src / "configure", *flags], cwd=binary, env=env, check=True)
    subprocess.run(["make", "-j" + str(jobs), "ffprobe", "ffmpeg"], cwd=binary, env=env, check=True)
    return binary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--mode", choices=("stock", "vive"), required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=2)
    args = p.parse_args()
    print(build(args.out.resolve(), args.archive.resolve(), args.mode, args.native_c.resolve(),
                args.cc, args.runtime.resolve(), args.j))
