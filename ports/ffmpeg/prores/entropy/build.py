"""Build the Surface coefficient decoder for FFmpeg's registered ProRes codec."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports


HERE = Path(__file__).resolve().parent
ROOTS = ("prores_dc_coefficients", "prores_ac_coefficients")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "prores_coefficients_vive.h"
    copyfile(HERE / header, out / header)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_prores_coefficients.a",
                           [(HERE / "coefficients.vive", ROOTS, ())])
