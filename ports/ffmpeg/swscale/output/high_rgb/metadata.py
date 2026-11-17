"""Shared-package exports for packed and planar high-depth RGB output."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_out_high_packed", "sws_out_high_planar")
PUBLIC_HEADER = "vive_swso_high_rgb.h"
HEADERS = (HERE / PUBLIC_HEADER, HERE / "swso_high_rgb_callbacks.h", HERE / "swso_high_gbr_x86.h",
           HERE / "swso_high_gbr_bind.h")
GROUPS = ((HERE / "color.vive", ROOTS, (HERE.parent / "rows.vive", HERE.parents[4] / "core/std/ambient_f32.vive")),)
