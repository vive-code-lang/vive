"""Build VP3, VP4 and Theora coefficient token decoding and DC prediction."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

ROOTS = ("vp3_read_coefficients", "vp4_read_coefficients")
PARSER = ("vp3_packet_picture",)
GROUPS = tuple((HERE / (source + ".vive"), (root,), (HERE / "syntax.vive",))
               for source, root in zip(("planes", "blocks"), ROOTS)) + ((HERE.parent / "parser.vive", PARSER, ()),)
LIBRARY = NativeLibrary(HERE, "vp3_tokens_vive.h", "vp3_tokens_adapter.h", "VIVE_VP3_TOKENS_LOCAL",
                        "libvive_vp3_tokens.a", GROUPS)
library = LIBRARY.build

if __name__ == "__main__":
    LIBRARY.main(__doc__)
