"""High-depth scalar tail of AArch64's vertical filter."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC_HEADER = "vive_swscale_output_arm.h"
HEADERS = (HERE / PUBLIC_HEADER, HERE / "swscale_output_arm.h")
GROUPS = ((HERE / "rows.vive", ("sws_arm_unsigned_tail",), (HERE.parent / "rows.vive",)),)
