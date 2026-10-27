"""Build registered MOV size-table callbacks inside pinned FFmpeg 8.1.1."""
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

NAMES = ("mov_unpack_sizes",)
BASE = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
        "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-version3",
        "--enable-protocol=file,pipe", "--enable-demuxer=mov", "--enable-muxer=data,adts",
        "--enable-decoder=h264,aac", "--enable-parser=h264,aac"]


def library(link, native, cc, runtime=None, source=None):
    inc = link / "include"
    inc.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "mov_sample_sizes.h", inc / "mov_sample_sizes.h")
    c = link / "mov_unpack_sizes.c"
    with c.open("wb") as out:
        subprocess.run([native, "export", source or HERE / "sizes.vive", NAMES[0], "vive_" + NAMES[0]], stdout=out, check=True)
    obj = c.with_suffix(".o")
    subprocess.run([cc, "-O2", "-fPIC", "-I", runtime or CORE / "runtime", "-c", c, "-o", obj], check=True)
    lib = link / "libvive_mov.a"
    subprocess.run(["ar", "rcs", lib, obj], check=True)
    return lib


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
            site = "call mov_size_field src zero i bits value ?"
            text = source.read_text()
            if text.count(site) != 1:
                raise ValueError("cannot identify size decoding")
            source = dest / "mutant.vive"
            text = text.replace("import ../size_field.vive", "import " + os.path.relpath(HERE.parent / "size_field.vive", dest))
            source.write_text(text.replace(site, site + "\n  shr value value 1"))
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
