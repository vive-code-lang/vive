"""Build the checked JPEG-LS encoder for FFmpeg's registered callback."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from mjpeg.jpegls_encode.entropy.build import GROUPS as ENTROPY

HERE = Path(__file__).resolve().parent
IMAGE = ("jls_encode_layout", "jls_encode_image")
ROW = ("jls_encode_line",)
PACKET = ("jls_packet_capacity", "jls_packet_write")
ROOTS = (*IMAGE, *ROW, *PACKET, *ENTROPY["write.vive"])


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("jls_encode.h", "jls_encode_registered.h", "jls_encode_rows.h",
                 "entropy/jls_write.h", "entropy/jls_write_adapter.h",
                 "packet/jls_packet_vive.h", "packet/jls_packet_adapter.h"):
        shutil.copyfile(HERE / name, link / Path(name).name)
    image, line, writer = HERE / "image.vive", HERE / "line.vive", HERE / "entropy/write.vive"
    groups = ((image, IMAGE, (image,)), (line, ROW, (line,)),
              (HERE / "packet/packet.vive", PACKET, ()), (writer, ENTROPY["write.vive"], ()))
    return archive_exports(link, compiler, runtime, cc, "jls_encode.h", "libvive_jpegls_encode.a", groups)
