"""Build the segment muxer packet, list and option procedures."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("segment_mux_" + name for name in ("packet", "reference", "schedule_list", "list_entry"))


def library(out, native, cc, runtime):
    source = HERE / "packet.vive"
    return archive_exports(out, native, runtime, cc, "vive_segment_mux.h",
                           "libvive_segment_mux.a", [(source, ROOTS, (source,))],
                           headers=HERE.glob("*.h"))
