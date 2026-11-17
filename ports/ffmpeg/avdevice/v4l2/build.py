"""Compile the Video4Linux format and output device workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {"formats": ("v4l2_format_match", "v4l2_lookup"),
           "output": ("v4l2_output_open", "v4l2_output_frame", "v4l2_output_close")}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_v4l2.h", out / "vive_v4l2.h")
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"),)) for name, roots in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_v4l2.h", "libvive_v4l2.a", groups)
