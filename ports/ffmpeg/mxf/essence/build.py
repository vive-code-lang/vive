"""Build MXF SMPTE essence packet extraction in FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mxf import build

ROOTS = {'packet.vive': ('mxf_eia608_packet', 'mxf_aes3_unpack', 'mxf_aes3_packet', 'mxf_encrypted_triplet')}
FLAGS = build.FLAGS


def library(out, core, native, cc, cflags=(), local_exports=False):
    return build.library(HERE, ROOTS, "mxf_essence", out, core, native, cc, cflags, local_exports)


if __name__ == "__main__":
    build.run(HERE, __doc__, "mxf_essence", ROOTS, library, "mxfdec")
