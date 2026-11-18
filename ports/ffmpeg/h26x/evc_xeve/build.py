"""Build the FFmpeg adapter to the optional XEVE encoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

INIT = ("evc_xeve_init",)
FRAMES = ("evc_xeve_frame", "evc_xeve_close", "evc_xeve_copy")
ROOTS = (*INIT, *FRAMES)
FLAGS = ("--enable-libxeve", "--enable-encoder=libxeve", "--enable-decoder=rawvideo",
         "--enable-parser=evc", "--enable-demuxer=rawvideo,evc,mov", "--enable-muxer=mov,mp4,evc,crc,framecrc",
         "--enable-bsf=evc_frame_merge,extract_extradata")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_evc_xeve.h", "vive_xeve_config.h", "xeve_config_adapter.h", "xeve_frame_adapter.h"):
        copyfile(HERE / name, out / name)
    config, encoder = HERE / "config.vive", HERE / "encoder.vive"
    return archive_exports(out, native, runtime, cc, "vive_evc_xeve.h", "libvive_evc_xeve.a",
                           [(config, INIT, (config,)), (encoder, FRAMES, (encoder,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
