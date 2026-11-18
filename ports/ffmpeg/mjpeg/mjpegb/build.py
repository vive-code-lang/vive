"""Register the checked Apple MJPEG-B and Media 100 packet reader."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mjpegb_frame",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("jpeg_b_vive.h", "jpeg_b_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    packet = HERE / "packet.vive"
    groups = ((packet, ROOTS, (packet,)), (HERE / "words.vive", ("mjpegb_word",), ()))
    return archive_exports(link, compiler, runtime, cc, "jpeg_b_vive.h", "libvive_mjpegb.a", groups)
