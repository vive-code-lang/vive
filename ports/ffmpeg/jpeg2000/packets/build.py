"""Build the checked JPEG 2000 packet decoder and incremental parser."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

BITS = ("j2kp_bits", "j2kp_align", "j2kp_passes", "j2kp_lblock", "j2kp_tree")
PARSER = ("j2kp_parse",)
GROUPS = {"bits.vive": BITS, "parser.vive": PARSER}
NATIVE = NativeLibrary(
    HERE, "j2kp.h", "j2kp_adapter.h", "VIVE_J2KP_LOCAL", "libvive_j2k_packets.a",
    tuple((HERE / name, roots, (HERE / name,)) for name, roots in GROUPS.items()),
    host_headers=("j2kp_parser_adapter.h", "j2kp_bits_adapter.h", "j2kp_length_adapter.h"),
)

if __name__ == "__main__":
    NATIVE.main(__doc__)
