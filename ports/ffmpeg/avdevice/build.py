"""Build libavdevice's checked registration and dispatch workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    "registry": ("device_category", "device_register", "device_next"),
    "dispatch": ("device_message", "device_free_list", "device_list", "device_list_context"),
    "input_context": ("device_input_context",),
}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_device.h", out / "vive_device.h")
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"),)) for name, roots in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_device.h", "libvive_avdevice.a", groups)
