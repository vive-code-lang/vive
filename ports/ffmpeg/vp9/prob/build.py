from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

ROOTS = ("vp9_adapt_coefficients", "vp9_adapt_modes")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vp9_adapt.h"
    copyfile(HERE / header, out / header)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_adapt.a",
                           [(HERE / "adapt.vive", ROOTS, ())])
