"""Build the common MJPEG, lossless JPEG and AMV bitstream writer."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
TABLES = tuple("mjpeg_writer_" + op for op in
               ("count", "extent", "codes", "quant", "capacity", "icc_chunk", "padding",
                "escape", "sampling", "range_allowed", "field", "octets"))
WIRE = ("mjpeg_writer_wire_table", "mjpeg_writer_header", "mjpeg_writer_trailer")
ROOTS = (*TABLES, *WIRE, "jpeg_amplitude_bits", "ff_put_bits_finish")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("mjpeg_writer.h", "writer_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    wire = HERE / "header.vive"
    return archive_exports(link, compiler, runtime, cc, "mjpeg_writer.h", "libvive_mjpeg_writer.a",
                           ((HERE / "tables.vive", TABLES, ()), (wire, WIRE, (wire,)),
                            (HERE.parent / "amplitude.vive", ("jpeg_amplitude_bits",), ()),
                            (HERE.parents[1] / "avcodec/put_bits.vive", ("ff_put_bits_finish",), ())))
