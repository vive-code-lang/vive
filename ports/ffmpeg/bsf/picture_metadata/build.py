"""Compile the three FFmpeg picture metadata filters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PRORES = ("prores_options", "prores_edit", "prores_packet")
HAP = ("hapqa_texture", "hapqa_packet")
DV = ("dv_marker_init", "dv_marker_next", "dv_marker_write", "dv_marker_packet")


def library(out, native, cc, runtime, source=HERE):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = [(source / name, roots[:-1], ()) for name, roots in
              (("prores.vive", PRORES), ("hapqa.vive", HAP), ("dv.vive", DV))]
    packet = source / "packet.vive"
    groups.append((packet, (PRORES[-1], HAP[-1], DV[-1]), (packet,)))
    return archive_exports(out, native, runtime, cc, "vive_picture_metadata.h",
                           "libvive_picture_metadata.a", groups)
