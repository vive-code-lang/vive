"""Compile framebuffer format, rectangle and registered device workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    "geometry": ("fbdev_pixel", "fbdev_copy", "fbdev_draw"),
    "device": ("fbdev_open", "fbdev_close", "fbdev_list"),
    "capture": ("fbdev_input_open", "fbdev_input_packet", "fbdev_input_close"),
    "playback": ("fbdev_output_open", "fbdev_output_packet", "fbdev_output_close"),
}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_fbdev.h", out / "vive_fbdev.h")
    groups = [(HERE / (key + ".vive"), names, () if key == "geometry" else (HERE / (key + ".vive"),))
              for key, names in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_fbdev.h", "libvive_fbdev.a", groups)
