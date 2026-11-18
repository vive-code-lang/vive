"""Build the HEVC picture-start callback in the registered FFmpeg decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

ROOTS = ("hevc_frame_start", "hevc_frame_fill")


def library(out, native, cc, runtime, flags=()):
    picture = HERE / "picture.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_frame.h", "libvive_hevc_frame.a",
                           [(picture, ROOTS, (picture,))], flags,
                           headers=(HERE / name for name in ("vive_hevc_frame.h", "hevc_frame_adapter.h")))


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
