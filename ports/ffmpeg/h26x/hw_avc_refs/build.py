"""Compile short-term AVC reference ordering shared by the Vulkan and VAAPI encoders."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hwa_ref_lists",)


def library(out, compiler, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_hw_avc_refs.h", "hw_avc_ref_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, "vive_hw_avc_refs.h", "libvive_hw_avc_refs.a",
                           ((HERE / "order.vive", ROOTS, ()),))
