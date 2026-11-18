"""Build the registered Matroska BlockAdditions mux provider."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PACKET = ("mkw_packet", "mkw_prefix")
TRACK = "mkw_track"
ROOTS = (*PACKET, TRACK, "mkw_open_slot")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_mkv_additions_mux.h"
    for name in (header, "mkv_additions_mux.h", "mkv_track_growth.h"):
        copyfile(HERE / name, link / name)
    source = HERE / "additions.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_mkv_additions_mux.a",
                           ((source, ROOTS, (source,)),))
