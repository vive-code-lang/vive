"""Build VVC transform-block reconstruction with FFmpeg's registered DSP workers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build

UNIT = HERE / "reconstruct.vive"
QUANT = HERE / "quant.vive"
INVERSE = HERE / "inverse.vive"
GROUPS = ((UNIT, ("vvc_it_unit",), (UNIT, QUANT, HERE / "lfnst.vive")),
          (INVERSE, ("vvc_it_inverse",), (INVERSE,)),
          (QUANT, ("vvc_it_qp", "vvc_it_scale_scan"), (QUANT,)))
ROOTS = {source.name: names for source, names, _ in GROUPS}
NATIVE = NativeLibrary(HERE, "vvc_intra_transform.h", "vvc_intra_transform_adapter.h",
                       "VIVE_VVC_INTRA_TRANSFORM_LOCAL", "libvive_vvc_intra_transform.a", GROUPS,
                       host_headers=("quant_decl.h", "quant_adapter.h"))
FLAGS = ("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc,mov,matroska",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return NATIVE.build(out, core, native, cc, local_exports, flags=cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="vvc/intra", groups=ROOTS, version3=False,
                           feature="vvc-reconstruction-transform")
