"""Surface pixel packing and strided image fill workers."""
from pathlib import Path

SOURCE = Path(__file__).with_name("color.vive")
ROOTS = ("img_color_fill", "img_color_rows")
GROUPS = ((SOURCE, ROOTS, (SOURCE,)),)
