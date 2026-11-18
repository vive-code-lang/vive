"""Build the shared JPEG packet state machine and ICC release."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mjpeg_packet_clear_icc", "mjpeg_packet_read")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("mjpeg_packet.h", "packet_adapter.h"):
        shutil.copyfile(HERE / header, link / header)
    source = HERE / "decode.vive"
    return archive_exports(link, compiler, runtime, cc, "mjpeg_packet.h", "libvive_mjpeg_packet.a",
                           ((source, (*ROOTS, "mjpeg_packet_profile"), (source,)),))
