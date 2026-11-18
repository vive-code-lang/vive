from pathlib import Path

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/frame_search"
ROOTS = ("mpv_me_p_frame", "mpv_me_b_frame", "mpv_me_pre_frame")


def library(out, native, cc, runtime):
    module = HERE / "frames.vive"
    return archive_exports(out, native, runtime, cc, "vive_mpv_me_frames.h", "libvive_mpv_me_frames.a",
                           [(module, ROOTS, (module,))], headers=HERE.glob("*_adapter.h"),
                           generated_header=True)


package = Package("mpv-me-frames", "mpegvideo/frame_search/ffmpeg.patch",
                  "libavcodec/motion_est", ROOTS, library, ("--enable-encoder=mpeg4,mpeg2video",))
