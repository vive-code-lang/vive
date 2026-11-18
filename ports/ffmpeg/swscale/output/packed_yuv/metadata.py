"""Native exports for the packed YUV, gray/alpha and monochrome row writers."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_yuv_pair", "sws_yuv_full", "sws_yuv_gray_alpha", "sws_yuv_packed_mono")
PUBLIC_HEADER = "vive_swscale_packed_yuv.h"
HEADERS = (HERE / PUBLIC_HEADER, HERE / "swscale_packed_yuv.h")
GROUPS = ((HERE / "wire.vive", ROOTS, (HERE.parent / "rows.vive",)),)
