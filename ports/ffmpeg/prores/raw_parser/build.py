"""Build the checked ProRes RAW frame-header parser used by libavcodec."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

ROOTS = ("prores_raw_frame_fields",)
source = ((HERE / "frame.vive", ROOTS, ()),)
LIBRARY = NativeLibrary(HERE, "prores_raw_parser_vive.h", "prores_raw_parser_adapter.h",
                        "VIVE_PRORES_RAW_PARSER_LOCAL", "libvive_prores_raw_parser.a",
                        source, value_roots=ROOTS)

if __name__ == "__main__":
    LIBRARY.main(__doc__)
