from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

PICTURE = ("vp9_device_picture", "vp9_device_references", "vp9_device_probabilities", "vp9_device_segments", "vp9_device_array")
NVDEC = ("vp9_nv_start",)
VAAPI = ("vp9_va_submit",)
VDPAU = ("vp9_vdp_slice", "vp9_vdp_profile")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vp9_device.h"
    for path in HERE.glob("*.h"):
        copyfile(path, out / path.name)
    source = HERE / "submission.vive"
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_device.a",
                           [(HERE / "picture.vive", PICTURE, ()), (source, NVDEC + VAAPI + VDPAU, (source,))])
