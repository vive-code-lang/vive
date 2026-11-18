"""Build the checked VP8 frame-tag and keyframe-header parser."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

ROOTS = ("vp8_frame_fields",)
source = ((HERE / "frame.vive", ROOTS, ()),)
LIBRARY = NativeLibrary(HERE, "vp8_parser_vive.h", "vp8_parser_adapter.h",
                        "VIVE_VP8_PARSER_LOCAL", "libvive_vp8_parser.a", source,
                        value_roots=ROOTS)

if __name__ == "__main__":
    LIBRARY.main(__doc__)
