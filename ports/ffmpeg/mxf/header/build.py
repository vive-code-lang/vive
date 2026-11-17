"""Build MXF header discovery and local sets in FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mxf import build

ROOTS = {'header.vive': ('mxf_header_item', 'mxf_header_open')}
FLAGS = build.FLAGS


def library(out, core, native, cc, cflags=(), local_exports=False):
    return build.library(HERE, ROOTS, "mxf_header", out, core, native, cc, cflags, local_exports)


if __name__ == "__main__":
    build.run(HERE, __doc__, "mxf_header", ROOTS, library, "mxfdec")
