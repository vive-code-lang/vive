"""Build libswscale's classic AVFrame slice and interval APIs."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FRAME = ("sws_frame_alignment", "sws_frame_start", "sws_frame_end", "sws_frame_send", "sws_frame_receive")
RANGE = ("sws_add_range",)


def library(out, native, cc, runtime):
    session, ranges = HERE / "session.vive", HERE / "ranges.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_frame.h", "libvive_sws_frame.a",
                           [(session, FRAME, (session, ranges)), (ranges, RANGE, (ranges,))],
                           headers=(HERE / name for name in ("vive_sws_frame.h", "swscale_frame_api.h", "swscale_range_list.h")))
