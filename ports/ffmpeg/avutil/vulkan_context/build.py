"""Compile the shared Vulkan contexts and their driver's typed ABI tables."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = tuple("vkc_" + name for name in ("status", "flags", "queue", "properties", "init", "release"))


def native_catalog(native):
    rows = {key: bytes(data).split(b"\0")[:-1] for key, _, data in checked_tables(native, HERE / "catalog.vive")}
    names = rows["vkc_result_names"]
    result = ["static const char *const vkc_labels[] = {" +
              ", ".join(c_string(v) for v in [*names, b"Unknown error"]) + "};",
              "static const uint8_t vkc_codes[] = {" +
              ", ".join(f"VKC_BE({v.decode()})" for v in names) + "};",
              "static const uint8_t vkc_bits[] = {"]
    for pair in rows["vkc_usage_pairs"]:
        result.append("    " + ", ".join(f"VKC_BE({v.decode()})" for v in pair.split()) + ",")
    result.append("};")
    for key in ("properties", "features"):
        result.append(f"static const VkCNode vkc_{key}[] = {{")
        for raw in rows["vkc_" + key]:
            field, ext, tag, *guard = raw.decode().split()
            if guard:
                result.append(f"#ifdef {guard[0]}")
            result.append(f"    {{ offsetof(FFVulkanContext, {field}), {ext}, {tag} }},")
            if guard:
                result.append("#endif")
        result.append("};")
    return "\n".join(result) + "\n"


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vulkan_context.h"
    copyfile(HERE / header, link / header)
    (link / "vkc_catalog.h").write_text(native_catalog(compiler))
    source = HERE / "properties.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vulkan_context.a", ((source, ROOTS, (source,)),))
