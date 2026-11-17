"""GLSL source, descriptor declarations and stage classification."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("vkst_stage", "vkst_header", "vkst_print_lines", "vkst_descriptors")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vulkan_shader_text.h"
    copyfile(HERE / header, link / header)
    data = {key: bytes(values).split(b"\0")[:-1] for key, _, values
            in checked_tables(native, HERE / "text.vive")}
    text = iter(data["vkst_text"])
    lines = [f"VKST_LITERAL({name.decode()}, {c_string(value)})" for name, value in zip(text, text)]
    lines.append("static const char *const vkst_classes[] = {" +
                 ", ".join(c_string(v) for v in data["vkst_class_names"]) + "};")
    lines.append("static const VkSTDescriptor vkst_kinds[] = {")
    for row in data["vkst_descriptors"]:
        name, label, *bits = row.decode().split()
        mask = sum(int(flag) << i for i, flag in enumerate(bits))
        c_label = "NULL" if label == "-" else c_string(label.encode())
        lines.append(f"   [VK_DESCRIPTOR_TYPE_{name}] = {{ {c_label}, {mask} }},")
    (link / "vkst_catalog.h").write_text("\n".join([*lines, "};", ""]))
    source = HERE / "source.vive"
    return archive_exports(link, native, runtime, cc, header, "libvive_vulkan_shader_text.a",
                           ((source, ROOTS, (source,)),))
