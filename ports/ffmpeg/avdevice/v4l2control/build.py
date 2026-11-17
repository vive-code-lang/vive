"""Build the V4L2 device, source enumeration and header workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    "device": ("v4ctrl_device", "v4ctrl_negotiate", "v4ctrl_probe", "v4ctrl_dev_name", "v4ctrl_list"),
    "header": ("v4ctrl_header",),
}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_v4ctrl.h", out / "vive_v4ctrl.h")
    groups = [(HERE / (n + ".vive"), names, (HERE / (n + ".vive"),)) for n, names in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_v4ctrl.h", "libvive_v4ctrl.a", groups)
