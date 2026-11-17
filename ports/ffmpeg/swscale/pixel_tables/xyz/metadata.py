"""Checked DCI XYZ12/RGB48 pixel transforms for libswscale."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC_HEADER = "vive_swscale_xyz.h"
HEADERS = (HERE / PUBLIC_HEADER, HERE / "swscale_xyz_callbacks.h",
           HERE.parents[2] / "avutil/plane_span.h", HERE.parents[2] / "avutil/overlap_view.h")
GROUPS = ((HERE / "transform.vive", ("sws_xyz_transform",), ()),)
