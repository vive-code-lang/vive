from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

MODULES = {"subpel": ("vp9_subpel_plane",), "predict": ("vp9_intra_predict",),
           "transform": ("vp9_inverse_add",)}
ROOTS = tuple(name for group in MODULES.values() for name in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vp9_pixel_dsp.h"
    copyfile(HERE.parent / "dsp_providers.h", out / "vive_vp9_dsp_providers.h")
    for name in (header, "vp9_subpel_dsp.h", "vp9_prediction_dsp.h", "vp9_transform_dsp.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_pixel_dsp.a",
                           [(HERE / (module + ".vive"), roots, ()) for module, roots in MODULES.items()])
