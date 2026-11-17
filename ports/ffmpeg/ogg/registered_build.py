"""Build FFmpeg 8.1.1 with the registered Ogg Opus packet callback."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "upstream"))
from build import prepare
from native_exports import export_sources
from avutil.local_exports import archive_exports
from ogg.codecs.registration import write_registration

EXPORTS = ("ogg_opus_ident", "ogg_opus_header", "ogg_opus_kind", "ogg_opus_anchor", "ogg_opus_clock")
CALLBACKS = ("ogg_opus_read_header", "ogg_opus_read_packet")
LACING = ("ogg_lace_table", "ogg_lace_span")
BASE = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
        "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
        "--enable-demuxer=ogg,pcm_s16le,flac", "--enable-muxer=ogg,opus,pcm_s16le,data,flac",
        "--enable-decoder=opus,pcm_s16le,flac", "--enable-encoder=opus,pcm_s16le,flac",
        "--enable-filter=aformat,aresample,anull"]
SANITIZERS = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]


def library(link, native, cc, runtime=None, source=None, sanitize=False):
    include = link / "include"
    include.mkdir(parents=True, exist_ok=True)
    write_registration(native, HERE / "codecs/registration.vive", include, ("opus",))
    for name in ("ogg_opus_registered.h", "ogg_opus_adapter.h"):
        shutil.copyfile(HERE / name, include / name)
    checked = source or HERE / "registered.vive"
    return archive_exports(link, native, runtime or CORE / "runtime", cc, "include/ogg_opus_registered.h",
                           "libvive_oggopus.a", [(checked, (*EXPORTS, *CALLBACKS), (checked,))],
                           SANITIZERS if sanitize else ())


def lacing_library(link, native, cc, runtime=None, source=None, sanitize=False):
    return archive_library(link, native, cc, runtime, source or HERE / "lacing.vive", sanitize,
                           "ogglacing", LACING, ("ogg_lacing.h",))


def archive_library(link, native, cc, runtime, source, sanitize, feature, exports, headers):
    include = link / "include"
    include.mkdir(parents=True, exist_ok=True)
    for name in headers:
        shutil.copyfile(HERE / name, include / name)
    objects = []
    for c in export_sources(native, link, [(source, exports)]):
        obj = c.with_suffix(".o")
        subprocess.run([cc, "-O2", "-fPIC", *(SANITIZERS if sanitize else []),
                        "-I", runtime or CORE / "runtime", "-c", c, "-o", obj], check=True)
        objects.append(obj)
    archive = link / ("libvive_" + feature + ".a")
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def build(out, archive, mode, native, cc, jobs, source=None, runtime=None, sanitize=False, lacing=False):
    out.mkdir(parents=True, exist_ok=True)
    src, build_dir = out / ("src-" + mode), out / mode
    prepare(src, archive)
    build_dir.mkdir(exist_ok=True)
    flags = [*BASE, "--cc=" + cc]
    if lacing:
        flags += ["--enable-encoder=vorbis", "--enable-decoder=vorbis"]
    cflags, ldflags = (SANITIZERS.copy(), SANITIZERS.copy()) if sanitize else ([], [])
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    if mode == "vive":
        link = out / "link"
        library(link, native, cc, runtime, source, sanitize)
        patches = ["registered"]
        if lacing:
            lacing_library(link, native, cc, runtime, sanitize=sanitize)
            patches.append("lacing")
            flags += ["--enable-libvive-ogglacing"]
        for name in patches:
            patch = HERE / (name + ".patch")
            if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
                subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavformat/oggparseopus.c").touch()
        if lacing:
            (src / "libavformat/oggdec.c").touch()
        flags += ["--enable-libvive-oggopus"]
        cflags.append("-I" + str(link / "include"))
        ldflags.append("-L" + str(link))
    if cflags:
        flags += ["--extra-cflags=" + " ".join(cflags), "--extra-ldflags=" + " ".join(ldflags)]
    if not (build_dir / "config.h").exists():
        subprocess.run([src / "configure", *flags], cwd=build_dir, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=build_dir, env=env, check=True)
    return build_dir


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--mode", choices=("stock", "vive"), required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--source", type=Path, help="alternate checked source for causal controls")
    p.add_argument("--sanitize", action="store_true", help="use a separate output root for instrumented builds")
    p.add_argument("--lacing", action="store_true", help="also select the shared Ogg lacing in a separate output root")
    p.add_argument("-j", type=int, default=2)
    o = p.parse_args()
    print(build(o.out.resolve(), o.archive.resolve(), o.mode, o.native_c.resolve(), o.cc, o.j,
                o.source, o.runtime.resolve(), o.sanitize, o.lacing))
