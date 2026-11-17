"""Build the registered checked HEVC SAO CTB controller and pixel transfers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

PIXELS = ("hevc_sao_copy_width", "hevc_sao_blit", "hevc_sao_cache", "hevc_sao_restore_pcm")
ROOTS = ("hevc_sao_ctb", *PIXELS)
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,matroska",
         "--enable-encoder=rawvideo", "--enable-muxer=framemd5,framecrc,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("hevc_sao_control.h", "hevc_sao_pixels.h", "ctb_adapter.h", "pixels_adapter.h"):
        copyfile(HERE / name, out / name)
    controller = HERE / "ctb.vive"
    return archive_exports(out, native, runtime, cc, "hevc_sao_control.h", "libvive_hevc_sao_control.a",
                           [(HERE / "pixels.vive", PIXELS, ()), (controller, ("hevc_sao_ctb",), (controller,))],
                           flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
