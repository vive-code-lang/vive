"""Surface exports used by the libavutil image layout and allocation APIs."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
LAYOUT = tuple("image_" + n for n in (
    "steps", "linesize", "linesizes", "sizes", "pointers", "alignment",
    "check_size", "sar", "palette",
))
ALLOCATION = ("image_clear_gap", "image_prepare")
GROUPS = ((HERE / "layout.vive", LAYOUT, ()),
          (HERE / "allocation.vive", ALLOCATION, (HERE / "allocation.vive",)))
ROOTS = LAYOUT + ALLOCATION
