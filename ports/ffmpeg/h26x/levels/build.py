"""Build the shared AVC/HEVC profile and level selectors with FFmpeg's bitstream filters."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

AVC = ("h264_level",)
HEVC = ("h265_profile", "h265_level")
FLAGS = ("--enable-parser=h264,hevc", "--enable-decoder=h264,hevc", "--enable-demuxer=h264,hevc,mov",
         "--enable-bsf=h264_metadata,hevc_metadata", "--enable-muxer=h264,hevc,framecrc")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_h26x_levels.h", "avc_levels_adapter.h", "hevc_levels_adapter.h"):
        copyfile(HERE / name, out / name)
    src = HERE / "levels.vive"
    return archive_exports(out, native, runtime, cc, "vive_h26x_levels.h", "libvive_levels.a",
                           [(src, (*AVC, *HEVC), (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
