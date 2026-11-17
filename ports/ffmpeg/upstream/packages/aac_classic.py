"""Register AAC raw-data-block syntax and float, fixed and LATM reconstruction workers."""
from aac.classic.build import GROUPS, library
from . import Package


def roots(*modules):
    return tuple(root for name in modules for root in GROUPS[name + ".vive"])


SYNTAX = roots("ics/window", "ics/prediction", "pce/layout", "scale/sections", "scale/gains",
               "tns/read", "stereo/read", "noise/pulse", "main/read", "ltp/read", "coupling/target")
LATM = roots("latm/decode/element")
USAC = roots("gain/complex", "gain/usac")


def reconstruction(precision):
    kernels = ("spectrum", "stereo", "noise", "main", "ltp", "coupling", "tns")
    return roots("coupling/header", "scale/dequant", "tns/plan", "gain/cce_" + precision,
                 *(f"{family}/{precision}" for family in kernels))


package = Package(
    "aac-classic", "aac/classic/ffmpeg.patch", "libavcodec/aac/aacdec", SYNTAX, library,
    ("--enable-decoder=aac,aac_fixed,aac_latm",),
    additional_callers=(
        ("libavcodec/aac/aacdec_float", reconstruction("float")),
        ("libavcodec/aac/aacdec_fixed", reconstruction("fixed")),
        ("libavcodec/aac/aacdec_usac", USAC),
    ),
    configured_roots=tuple(("CONFIG_AAC_LATM_DECODER", root) for root in LATM),
    caller_conditions=(
        ("libavcodec/aac/aacdec_float", "CONFIG_AAC_DECODER"),
        ("libavcodec/aac/aacdec_fixed", "CONFIG_AAC_FIXED_DECODER"),
    ),
)
