"""Materialize the Vulkan headers' available subset of the checked extension catalog."""
from pathlib import Path

from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
WORKERS = {
    "device_create/names": tuple("vkdcn_" + root for root in
                                 ("optional", "release", "debug_log", "extensions", "layers")),
    "device_create/instance": ("vkdci_instance",),
    "device_create/select": ("vkdcs_select",),
}


def extension_catalog(native):
    (_, _, data), = checked_tables(native, HERE / "catalog.vive")
    rows = {"instance": [], "device": []}
    for entry in bytes(data).split(b"\0")[:-1]:
        scope, name, flag, condition = entry.decode("ascii").split()
        row = f"    {{ {name}_EXTENSION_NAME, {flag} }},"
        if condition != "-":
            rows[scope].extend((f"#ifdef {condition}", row, "#endif"))
        else:
            rows[scope].append(row)
    return "\n".join(line for scope, values in rows.items() for line in
                     (f"static const VulkanOptExtension optional_{scope}_exts[] = {{",
                      *values, "    { 0 },", "};", ""))
