"""Build AVC slice headers, reference setup and queue admission."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

CALLERS = {"queue.vive": ("avc_queue_slice", "avc_slice_type_index"),
           "header.vive": ("avc_slice_header",),
           "setup.vive": ("avc_slice_position", "avc_slice_ref_map", "avc_slice_publish")}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, flags=(), local=False):
    return annexb_build.library(HERE, out, core, native, cc, flags, local, CALLERS,
                                "vive_avc_slice_admission.h", "VIVE_AVC_SLICE_ADMISSION_LOCAL",
                                extra_headers=(HERE / "vive_avc_slice_header.h", HERE / "avc_slice_header_adapter.h",
                                               HERE / "vive_avc_slice_reference.h", HERE / "avc_slice_reference_adapter.h",
                                               HERE.parent / "bit_context.h"))


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_slice", groups=CALLERS, version3=False)
