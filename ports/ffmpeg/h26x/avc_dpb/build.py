"""Build FFmpeg's H.264 decoded-picture buffer and reference lists."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {
    "picture_num.vive": ("avc_pic_num",),
    "store.vive": ("avc_dpb_print", "avc_dpb_find", "avc_dpb_remove_at",
                   "avc_dpb_remove_short", "avc_dpb_remove_long", "avc_dpb_clear"),
    "lists.vive": ("avc_dpb_field", "avc_dpb_mismatch", "avc_dpb_initial_lists", "avc_dpb_mbaff_lists"),
    "reorder.vive": ("avc_reorder",),
    "syntax.vive": ("avc_dpb_read_reordering", "avc_dpb_read_marking"),
    "marking.vive": ("avc_mark_refs",),
}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    headers = [HERE / (name + suffix) for name in ("lists", "marking", "reorder", "store", "syntax")
               for suffix in ("_adapter.h", "_api.h")]
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "vive_avc_dpb.h", "VIVE_AVC_DPB_LOCAL",
                                extra_headers=(*headers, HERE.parent / "bit_context.h"))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="h264_refs", groups=GROUPS,
                            version3=False)
