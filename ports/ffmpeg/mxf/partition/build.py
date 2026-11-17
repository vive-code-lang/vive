"""Build MXF partition and primer packs in FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mxf import build

ROOTS = {'partition.vive': ('mxf_primer', 'mxf_partition_pack', 'mxf_partition_score', 'mxf_metadata_add')}
FLAGS = build.FLAGS


def library(out, core, native, cc, cflags=(), local_exports=False):
    return build.library(HERE, ROOTS, "mxf_partition", out, core, native, cc, cflags, local_exports)


if __name__ == "__main__":
    build.run(HERE, __doc__, "mxf_partition", ROOTS, library, "mxfdec")
