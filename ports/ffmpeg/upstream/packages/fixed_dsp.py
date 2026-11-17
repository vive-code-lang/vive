"""Install the seven portable callbacks in FFmpeg's fixed-point DSP context."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/fixed_dsp"
ROOTS = tuple("av_fixed_" + name for name in ("product", "window", "dot", "butterflies"))
LIBRARY = NativeLibrary(HERE, "vive_fixed_dsp.h", "fixed_dsp_adapter.h",
                        "VIVE_FIXED_DSP_LOCAL", "libvive_fixed_dsp.a",
                        ((HERE / "vectors.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "overlap_view.h", out / "overlap_view.h")
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("fixed-dsp", "avutil/fixed_dsp/ffmpeg.patch", "libavutil/fixed_dsp",
                  ROOTS, library, ())
