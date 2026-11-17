"""Build the OSS input, output and driver-negotiation workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {"open": ("oss_format", "oss_open", "oss_close"),
           "capture": ("oss_flip", "oss_input_open", "oss_input_packet", "oss_input_close"),
           "playback": ("oss_output_open", "oss_output_packet", "oss_output_close")}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_oss.h", out / "vive_oss.h")
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"),)) for name, roots in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_oss.h", "libvive_oss.a", groups)
