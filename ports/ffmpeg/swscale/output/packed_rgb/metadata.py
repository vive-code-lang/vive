"""Checked packed RGB writers selected by libswscale/output.c."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROWS = HERE.parent / "rows.vive"
GROUPS = (
    (HERE / "lookup.vive", ("sws_out_rgb_lookup",), (ROWS,)),
    (HERE / "power.vive", ("sws_out_rgb_power",), (ROWS,)),
    (HERE / "filter.vive", ("sws_out_rgb_eighths",), (ROWS,)),
    (HERE / "full.vive", ("sws_out_rgb_full",), (ROWS,)),
)
PUBLIC_HEADER = "vive_swscale_packed_rgb.h"
HEADERS = (HERE / PUBLIC_HEADER, HERE / "swscale_packed_rgb.h", HERE / "swscale_packed_rgb_x86.h", HERE / "swscale_packed_rgb_power.h",
           HERE / "swscale_packed_rgb_loong.h")
