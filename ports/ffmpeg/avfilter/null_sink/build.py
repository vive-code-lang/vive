"""Build the audio and video null sinks with checked frame ownership."""
from pathlib import Path
import shutil
import subprocess

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = ("null_sink_frame",)
FILTERS = "--enable-filter=anullsink,nullsink"
COMPONENTS = (FILTERS, "--enable-filter=asplit,split", "--enable-demuxer=pcm_s16le,rawvideo",
              "--enable-decoder=pcm_s16le,rawvideo", "--enable-muxer=pcm_s16le,rawvideo,framecrc")


def library(out, native, cc, runtime, flags=()):
    inc = out / HERE.name
    inc.mkdir(parents=True, exist_ok=True)
    for header in ("sink.h", "sink_adapter.h"):
        shutil.copyfile(HERE / header, inc / header)
    src = HERE / "sink.vive"
    archive = archive_exports(out, native, runtime, cc, "null_sink/sink.h", "libvive_null_sink.a",
                              [(src, ROOTS, (src,))], flags)
    obj = out / "release.o"
    subprocess.run([cc, "-std=c11", "-fPIC", *flags, "-I", HERE, "-c", HERE / "release.c", "-o", obj], check=True)
    subprocess.run(["ar", "r", archive, obj], check=True)
    return archive


if __name__ == "__main__":
    def registered(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered, version3=False, programs=("ffmpeg",))
