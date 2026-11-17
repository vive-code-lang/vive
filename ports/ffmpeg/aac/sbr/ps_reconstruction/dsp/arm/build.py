"""Install the float Parametric Stereo DSP selected by ARM NEON."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
HEADER = "vive_aac_psneon.h"
ROOTS = tuple("aac_psneon_" + name for name in
              ("select", "count", "energy", "scale", "deinterleave", "filter", "interpolate"))


def groups():
    yield HERE / "neon.vive", ROOTS, (HERE / "arithmetic.vive", HERE.parent / "samples_float.vive")


def install(out):
    for name in (HEADER, "aac_psneon_adapter.h"):
        copyfile(HERE / name, out / name)
