"""Register AAC floating/fixed quantization tables and the shared audio synthesis windows."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "aac/math_tables"
HEADER = "vive_aac_math_tables.h"


def library(out, compiler, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / HEADER, out / HEADER)
    roots = HERE / "roots.vive"
    windows = HERE / "windows.vive"
    bessel = HERE.parents[1] / "avutil/bessel/bessel.vive"
    groups = (
        (HERE / "scales.vive", ("aac_gain_tables",), ()),
        (roots, ("aac_cbrt_odd", "aac_cbrt_pack"), (roots,)),
        (windows, ("aac_kbd_window", "aac_sine_window"), (windows, bessel)),
    )
    return archive_exports(out, compiler, runtime, cc, HEADER, "libvive_aac_math_tables.a", groups)


CBRT = "libavcodec/cbrt_data"
FIXED = "libavcodec/aac/aacdec_fixed"
COMMON = "libavcodec/cbrt_tablegen_common"
package = Package(
    "aac-math-tables", "aac/math_tables/ffmpeg.patch", "libavcodec/kbdwin", ("aac_kbd_window",),
    library, ("--enable-decoder=aac,aac_fixed", "--enable-encoder=aac"),
    additional_callers=(("libavcodec/aactab", ()), ("libavcodec/sinewin", ("aac_sine_window",)),
                        (CBRT, ()), (CBRT + "_fixed", ()), (COMMON, ("aac_cbrt_odd",)), (FIXED, ())),
    caller_conditions=((CBRT, "CONFIG_AAC_DECODER"), (CBRT + "_fixed", "CONFIG_AAC_FIXED_DECODER"),
                       (COMMON, ("CONFIG_AAC_DECODER", "!CONFIG_HARDCODED_TABLES")),
                       (COMMON, ("CONFIG_AAC_FIXED_DECODER", "!CONFIG_HARDCODED_TABLES")),
                       (FIXED, "CONFIG_AAC_FIXED_DECODER"), ("libavcodec/sinewin", "CONFIG_SINEWIN")),
    caller_features=(("libavcodec/aactab", "CONFIG_AAC_DECODER", ("aac_gain_tables",)),
                     ("libavcodec/aactab", "CONFIG_AAC_ENCODER", ("aac_gain_tables",)),
                     (CBRT, "!CONFIG_HARDCODED_TABLES", ("aac_cbrt_pack",)),
                     (CBRT + "_fixed", "!CONFIG_HARDCODED_TABLES", ("aac_cbrt_pack",)),
                     (FIXED, "!CONFIG_HARDCODED_TABLES", ("aac_sine_window",))),
)
