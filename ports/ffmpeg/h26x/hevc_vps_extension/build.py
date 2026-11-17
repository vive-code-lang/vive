"""Build the checked multilayer HEVC video parameter set extension."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("hevc_vps_extension",)
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo",
         "--enable-filter=setpts", "--enable-protocol=concat")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_hevc_vps_extension.h", "vps_extension_adapter.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    source = HERE / "extension.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_vps_extension.h",
                           "libvive_hevc_vps_extension.a", [(source, ROOTS, (source,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
