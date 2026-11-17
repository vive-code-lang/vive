"""Build checked Matroska frame publication and skip-sample packet data."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_frame_publish", "mkv_frame_skip_samples")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_frame_output.h", link / "mkv_frame_output.h")
    src = HERE / "packet.vive"
    return archive_exports(link, native, runtime, cc, "mkv_frame_output.h", "libvive_mkv_frame_output.a",
                           ((src, ROOTS, (src,)),))
