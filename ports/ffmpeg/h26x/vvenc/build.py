"""Build FFmpeg's checked integration with the optional VVenC encoder library."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

SETUP = ("vvenc_init",)
FRAMES = ("vvenc_frame", "vvenc_close", "vvenc_log", "vvenc_payload")
ROOTS = (*SETUP, *FRAMES)
FLAGS = ("--enable-libvvenc", "--enable-encoder=libvvenc,rawvideo", "--enable-decoder=rawvideo,vvc",
         "--enable-parser=vvc", "--enable-demuxer=rawvideo,vvc,mov",
         "--enable-muxer=vvc,mov,mp4,framecrc,framemd5,rawvideo", "--enable-filter=format,scale")


def library(out, native, cc, runtime, flags=()):
    include = out / "vvenc_surface"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_vvenc.h", out / "vive_vvenc.h")
    for name in ("config_adapter.h", "frame_adapter.h"):
        copyfile(HERE / name, include / name)
    config, frames = HERE / "config.vive", HERE / "encoder.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvenc.h", "libvive_vvenc.a",
                           [(config, SETUP, (config,)), (frames, FRAMES, (frames,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
