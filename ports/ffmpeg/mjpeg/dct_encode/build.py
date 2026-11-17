"""Build MJPEG and AMV coefficient, entropy and frame procedures."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
BLOCK = tuple("jpeg_dct_" + name for name in ("macroblock", "block", "trellis", "histogram", "replay"))
FRAME = tuple("jpeg_dct_" + name for name in ("init", "close", "header", "stuffing", "amv", "ranges"))
OPTIMAL = ("jpeg_dct_optimal",)
ROOTS = BLOCK + FRAME


def library(link, compiler, cc, runtime):
    link.mkdir(exist_ok=True, parents=True)
    for name in ("jdct.h", "jdct_registered.h", "jdct_optimal.h", "jdct_lengths.h"):
        shutil.copyfile(HERE / name, link / name)
    block, frame = HERE / "coefficients.vive", HERE / "encoder.vive"
    lengths = (*OPTIMAL, "jpeg_dct_length_histogram")
    groups = ((block, BLOCK, (block,)), (frame, FRAME, (frame,)), (HERE / "huffman.vive", lengths, ()))
    return archive_exports(link, compiler, runtime, cc, "jdct.h", "libvive_mjpeg_dct_encode.a", groups)
