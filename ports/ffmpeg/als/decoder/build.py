"""Build the registered MPEG-4 ALS decoder's checked workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from als.blocks import build as blocks

HERE = Path(__file__).resolve().parent
UNITS = {
    "config": ("als_config", "als_map"),
    "frame": ("als_output", "als_crc_order", "als_decode_frame"),
    "lifetime": ("als_open", "als_close", "als_reset"),
    "schedule": ("als_frame_header", "als_history", "als_schedule"),
}
ROOTS = (*[root for roots in UNITS.values() for root in roots],
         *[root for root in blocks.ROOTS if root != "als_rice_word"])


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    copyfile(HERE.parents[1]/"bitstream/state.h", out/"als_bit_state.h")
    for header in blocks.HEADERS:
        copyfile(blocks.HERE / header, out / header)
    groups = list(blocks.GROUPS)
    for unit, names in UNITS.items():
        source = HERE / (unit + ".vive")
        groups.append((source, names, (source,)))
    return archive_exports(out, compiler, runtime, cc, "als_decoder.h", "libvive_als_decoder.a", groups)
