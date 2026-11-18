"""Build Vulkan Video's AV1 picture and submission workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PICTURE = ("av1_vk_depth", "av1_vk_reference_layout", "av1_vk_hints", "av1_vk_segments",
           "av1_vk_axis", "av1_vk_restoration", "av1_vk_references")
SUBMISSION = ("av1_vk_slice", "av1_vk_end")
ROOTS = (*PICTURE, *SUBMISSION)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("av1_vk_api.h", "av1_vk_refs.h", "av1_vk_submit.h"):
        copyfile(HERE / name, out / name)
    units = ((HERE / "picture.vive", PICTURE), (HERE / "submission.vive", SUBMISSION))
    return archive_exports(out, compiler, runtime, cc, "av1_vk_api.h", "libvive_av1_vulkan.a",
                           [(source, names, (source,)) for source, names in units])
