"""Build MXF shared format descriptors in FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mxf import build

ROOTS = {'format.vive': ('mxf_pixel_layout', 'mxf_content_rate')}
FLAGS = build.FLAGS


def library(out, core, native, cc, cflags=(), local_exports=False):
    return build.library(HERE, ROOTS, "mxf_common", out, core, native, cc, cflags, local_exports)


if __name__ == "__main__":
    build.run(HERE, __doc__, "mxf_common", ROOTS, library, "mxf")
