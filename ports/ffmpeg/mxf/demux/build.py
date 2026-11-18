"""Build MXF demux KLV framing in FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mxf import build

ROOTS = {'klv.vive': ('mxf_read_ber', 'mxf_read_sync', 'mxf_klv_packet', 'mxf_probe_key', 'mxf_track', 'mxf_body_sid')}
FLAGS = build.FLAGS


def library(out, core, native, cc, cflags=(), local_exports=False):
    return build.library(HERE, ROOTS, "mxf_demux", out, core, native, cc, cflags, local_exports)


if __name__ == "__main__":
    build.run(HERE, __doc__, "mxf_demux", ROOTS, library, "mxfdec")
