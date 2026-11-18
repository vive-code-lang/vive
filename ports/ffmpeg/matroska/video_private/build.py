"""Build Matroska QuickTime and native video CodecPrivate handlers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
QUICKTIME = ("mkv_qt_read", "mkv_qt_prepend", "mkv_qt_descriptor")
VIDEO = ("mkv_video_private_read",)
ROOTS = (*QUICKTIME, *VIDEO)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_video_private.h", link / "mkv_video_private.h")
    qt, vid = HERE / "quicktime.vive", HERE / "video.vive"
    groups = ((qt, QUICKTIME, (qt,)), (vid, VIDEO, (vid, qt)))
    return archive_exports(link, native, runtime, cc, "mkv_video_private.h", "libvive_mkv_video_private.a", groups)
