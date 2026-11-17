"""Build the checked IAMF object graph used by FFmpeg stream groups."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
OBJECTS = ("ff_iamf_new_root", "ff_iamf_add_child", "ff_iamf_get_child", "ff_iamf_class_step")
PARAMETERS = ("ff_iamf_parameter",)
RELEASE = ("ff_iamf_drop_audio", "ff_iamf_drop_mix")
ROOTS = OBJECTS + PARAMETERS + RELEASE


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_iamf_objects.h", "iamf_adapter.h"):
        copyfile(HERE / name, out / name)
    objects, parameters, release = (HERE / path for path in ("objects.vive", "parameters.vive", "release.vive"))
    return archive_exports(out, native, runtime, cc, "vive_iamf_objects.h", "libvive_iamf_objects.a",
                           [(objects, OBJECTS, (objects,)), (parameters, PARAMETERS, (objects, parameters)),
                            (release, RELEASE, (objects, release))])
