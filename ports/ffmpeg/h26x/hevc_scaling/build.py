"""Install HEVC quantization matrix and pixel-format workers for libavcodec."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_scaling_defaults", "hevc_scaling_data", "hevc_scaling_format")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_scaling.h"
    for name in (header, "hevc_scaling_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "bit_context.h")
    source = HERE / "scaling.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_scaling.a",
                           [(source, ROOTS, ())])
