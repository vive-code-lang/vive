"""Build AV1 temporal-unit parsing, picture metadata and shared frame-rate calculation."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
VALUES = ("av1_decode_format", "av1_frame_rate")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "av1_metadata.h"
    for name in (header, "av1_picture_formats.h", "av1_parser_host.h", "av1_packet_host.h"):
        copyfile(HERE / name, out / name)
    driver = HERE / "parser.vive"
    packet = HERE / "packet.vive"
    groups = ((HERE / "picture.vive", VALUES, ()), (driver, ("av1_parser_read",), (driver,)),
              (packet, ("av1_split_packet",), (packet,)))
    return archive_exports(out, compiler, runtime, cc, header, "libvive_av1_picture.a",
                           groups, value_roots=VALUES)
