"""Build the H.266 inter prediction and motion-refinement pixel workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {
    "blend.vive": ("vvc_inter_blend", "vvc_inter_ciip"),
    "flow.vive": ("vvc_inter_fetch", "vvc_inter_prof", "vvc_inter_prof_put", "vvc_inter_bdof"),
    "dmvr.vive": ("vvc_dmvr", "vvc_dmvr_sad"),
}


def library(out, native, cc, runtime):
    include = out / "vvc_inter_pixels"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("registered.h", "platform.h", "blend.h", "flow.h", "dmvr.h", "sad.h"):
        copyfile(HERE / name, include / name)
    copyfile(HERE.parent / "pixel_plane.h", out / "h26x_pixel_plane.h")
    copyfile(HERE / "vive_vvc_inter_pixels.h", out / "vive_vvc_inter_pixels.h")
    return archive_exports(out, native, runtime, cc, "vive_vvc_inter_pixels.h", "libvive_vvc_inter_pixels.a",
                           [(HERE / source, names, ()) for source, names in GROUPS.items()])
