"""Build FFmpeg's registered FFV1 header and entropy readers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build
from range_coder.build import FLAGS

QUANT = HERE / "quantizer.vive"
HEADERS = HERE / "headers.vive"
GROUPS = ((QUANT, ("ff1_symbol", "ff1_quantizer"), (QUANT,)),
          (HERE / "predictors.vive", ("ff1_transitions", "ff1_initial_values"), (QUANT,)),
          (HERE / "format.vive", ("ff1_pixel_format",), ()),
          (HEADERS, ("ff1_extra", "ff1_frame"), (QUANT, HEADERS)))
ROOTS = {src.name: names for src, names, _ in GROUPS}
NATIVE = NativeLibrary(HERE, "ffv1_syntax.h", "ffv1_syntax_adapter.h", "VIVE_FF1_SYNTAX_LOCAL",
                       "libvive_ffv1_syntax.a", GROUPS, host_headers=("format_adapter.h",))

def library(out, core, native, cc, cflags=(), local_exports=False):
    return NATIVE.build(out, core, native, cc, local_exports, flags=cflags)

if __name__ == "__main__":
    from upstream.packages.range_coder import package as range_coder
    a = annexb_build.options(HERE, __doc__)
    annexb_build.registered(a, HERE, FLAGS, library, unit="ffv1_parse", groups=ROOTS,
                            feature="ffv1-syntax", version3=False, companions=(range_coder,))
