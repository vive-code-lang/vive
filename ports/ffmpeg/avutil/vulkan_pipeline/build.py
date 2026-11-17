"""SPIR-V specialization, pipeline objects, samplers and release."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("vkpl_link", "vkpl_release", "vkpl_sampler", "vkpl_push")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vulkan_pipeline.h"
    copyfile(HERE / header, link / header)
    lines = []
    for name, _, data in checked_tables(compiler, HERE / "messages.vive"):
        labels = bytes(data).split(b"\0")[:-1]
        lines.append(f"static const char *const {name}[] = {{ " + ", ".join(c_string(v) for v in labels) + " };")
    (link / "vkpl_messages.h").write_text("\n".join(lines) + "\n")
    source = HERE / "pipeline.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vulkan_pipeline.a",
                           ((source, (*ROOTS, "vkpl_mode"), (source,)),))
