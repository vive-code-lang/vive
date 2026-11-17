"""Checked row writers matching the native x86 output callback conventions."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_x86_fast_plane", "sws_x86_interleaved", "sws_x86_centered_single", "sws_x86_yuyv")
PUBLIC_HEADER = "vive_swscale_output_x86.h"
HEADERS = (HERE / PUBLIC_HEADER, HERE / "swscale_output_x86.h", HERE / "swscale_output_x86_bind.h")
GROUPS = ((HERE / "rows.vive", ROOTS, (HERE.parent / "rows.vive",)),)
