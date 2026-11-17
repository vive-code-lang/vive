"""Checked packed-color and planar scans in FFmpeg's lossless JPEG encoder."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FRAME = ("ljpeg_enc_capacity", "ljpeg_enc_open", "ljpeg_enc_frame")
PACKED = ("ljpeg_enc_packed",)
PLANAR = ("ljpeg_enc_planar",)
FLUSH = ("ff_put_bits_finish",)
ROOTS = (*FRAME[1:], *PACKED, *PLANAR, *FLUSH)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("ljpeg_encode.h", "ljpeg_registered.h"):
        shutil.copyfile(HERE / name, link / name)
    frame = HERE / "frame.vive"
    groups = ((frame, FRAME, (frame,)), (HERE / "packed.vive", PACKED, ()),
              (HERE / "planar.vive", PLANAR, ()), (HERE.parents[1] / "avcodec/put_bits.vive", FLUSH, ()))
    return archive_exports(link, compiler, runtime, cc, "ljpeg_encode.h", "libvive_ljpeg_encode.a", groups)
