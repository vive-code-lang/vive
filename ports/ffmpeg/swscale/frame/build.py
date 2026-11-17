"""Build libswscale's classic AVFrame slice and interval APIs."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FRAME = ("sws_frame_alignment", "sws_frame_start", "sws_frame_end", "sws_frame_send", "sws_frame_receive")
RANGE = ("sws_add_range",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_sws_frame.h", "swscale_frame_api.h", "swscale_range_list.h"):
        copyfile(HERE / header, out / header)
    session, ranges = HERE / "session.vive", HERE / "ranges.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_frame.h", "libvive_sws_frame.a",
                           [(session, FRAME, (session, ranges)), (ranges, RANGE, (ranges,))])
