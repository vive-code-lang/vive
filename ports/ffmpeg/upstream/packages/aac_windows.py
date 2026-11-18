"""Register AAC short/long and low-delay synthesis in the float and fixed decoders."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "aac/windows"
FLOAT, FIXED = ("aac_window_float", "aac_eld_float"), ("aac_window_fixed", "aac_eld_fixed", "aac_clip_output")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_aac_windows.h", "aac_synthesis_windows.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / "overlap.vive", ("aac_window_stride",), ())]
    for name, roots in (("float", FLOAT), ("fixed", FIXED)):
        source = HERE / (name + ".vive")
        groups.append((source, roots, (source, HERE / "overlap.vive")))
    return archive_exports(out, compiler, runtime, cc, "vive_aac_windows.h", "libvive_aac_windows.a", groups)


package = Package("aac-windows", "aac/windows/ffmpeg.patch", "libavcodec/aac/aacdec_float", FLOAT, library,
                  ("--enable-decoder=aac,aac_fixed",),
                  additional_callers=(("libavcodec/aac/aacdec_fixed", FIXED),),
                  caller_conditions=(("libavcodec/aac/aacdec_float", "CONFIG_AAC_DECODER"),
                                     ("libavcodec/aac/aacdec_fixed", "CONFIG_AAC_FIXED_DECODER")))
