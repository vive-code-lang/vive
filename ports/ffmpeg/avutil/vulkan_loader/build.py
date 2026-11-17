"""Build the checked Vulkan extension lookup and staged command loader."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("vkl_extensions", "vkl_load")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vulkan_loader.h"
    for name in (header, 'vulkan_loader_adapter.h'):
        copyfile(HERE / name, link / name)
    rows = {key: [r.decode().split() for r in bytes(values).split(b"\0")[:-1]]
            for key, _, values in checked_tables(native, HERE / "catalog.vive")}
    extensions = ["static const VKLExtension vkl_extensions[] = {"]
    for name, guard, flag in sorted(rows["vkl_extensions"]):
        if guard != "-":
            extensions.append(f"#ifdef {guard}")
        extensions.append(f"    {{ {c_string(name.encode())}, {flag} }},")
        if guard != "-":
            extensions.append("#endif")
    (link / "vkl_extensions.h").write_text("\n".join([*extensions, "};", ""]))
    layout = []
    for table, macro in (("vkl_functions", "FN_LIST"), ("vkl_win32", "FN_LIST_WIN32")):
        commands = ["    M(" + ", ".join(row) + ")" for row in rows[table]]
        layout.append((" " + chr(92) + "\n").join([f"#define {macro}(M)", *commands]))
    (link / "vkl_functions.h").write_text("\n\n".join(layout) + "\n")
    src = HERE / "loader.vive"
    return archive_exports(link, native, runtime, cc, header, "libvive_vulkan_loader.a",
                           ((src, ROOTS, (src,)),))
