from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

MODULES = {
    "bytes": ("neutral_chroma", "alpha_payload", "copy_payload", "accumulate_error", "packet_flags", "move_sse"),
    "metadata": ("may_drop", "metadata_submit", "metadata_apply", "metadata_clear", "frame_list_clear"),
    "queue": ("drain_packets", "append_frame", "store_frame"),
    "roi": ("roi_geometry", "roi_segments", "roi_paint", "roi_policy"),
    "frame": ("unsigned_option", "layer_plan", "frame_duration", "alpha_needed", "encode_frame", "image_metadata"),
}
ROOTS = tuple("vpx_" + n for group in MODULES.values() for n in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_vpx_encode_frames.h"
    copyfile(HERE / header, out / header)
    for adapter in HERE.glob("*_host.h"):
        copyfile(adapter, out / ("vpx_encode_" + adapter.name))
    groups = []
    for module, names in MODULES.items():
        source = HERE / (module + ".vive")
        groups.append((source, tuple("vpx_" + n for n in names), () if module == "bytes" else (source,)))
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vpx_encode_frames.a", groups)
