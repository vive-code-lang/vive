"""AltiVec and VSX planar and packed YUV writer conventions."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC_HEADER = "vive_swscale_power_planes.h"
HEADERS = (HERE / PUBLIC_HEADER, HERE / "swscale_power_planes.h")
GROUPS = ((HERE / "yuv.vive", ("sws_power_yuv_422",), (HERE.parent / "rows.vive",)),
          (HERE / "planes.vive", ("sws_power_plane",), (HERE.parent / "rows.vive", HERE.parents[4] / "core/std/ambient_f32.vive")),)
