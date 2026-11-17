"""Build the checked pixel representations, Vulkan views and component mapping."""
from collections import defaultdict
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
FORMAT_ROOTS = tuple("vkimg_" + n for n in ("rgb", "aspect", "perm", "label"))

VIEW_ROOTS = ("vkimg_one", "vkimg_many", "vkimg_dispose", "vkimg_barrier")
ROOTS = FORMAT_ROOTS + VIEW_ROOTS

def catalog(native):
    tables = {key: [row.decode().split() for row in bytes(data).split(b"\0")[:-1]]
              for key, _, data in checked_tables(native, HERE / "formats.vive")}
    entries = defaultdict(lambda: [0, 0, 0])
    labels = [None, "rgba32f"]
    modes = [[1, 1, 1, 1]]
    for family, row in enumerate(tables["vkimg_modes"], start=1):
        mode = []
        for label in row[:4]:
            label = None if label == "NULL" else label
            if label not in labels:
                labels.append(label)
            mode.append(labels.index(label))
        modes.append(mode)
        for fmt in row[4:]:
            entries[fmt][0] = family
    for fmt in tables["vkimg_color_formats"][0]:
        entries[fmt][1] = 1
    for row in tables["vkimg_permutations"]:
        order = sum(int(n) << (i * 2) for i, n in enumerate(row[:4]))
        for fmt in row[4:]:
            entries[fmt][2] = order
    names = ", ".join("NULL" if v is None else c_string(v.encode()) for v in labels)
    data = ", ".join(str(v) for row in modes for v in row)
    lines = [f"static const char *const vki_names[] = {{ {names} }};",
             f"static const uint8_t vki_modes[] = {{ {data} }};",
             "static const uint8_t vki_pixels[AV_PIX_FMT_NB][3] = {"]
    for fmt, values in sorted(entries.items()):
        lines.append(f"    [AV_PIX_FMT_{fmt}] = {{ " + ", ".join(map(str, values)) + " },")
    lines += ["};", "static const uint8_t vki_view_families[] = {"]
    for row in tables["vkimg_view_formats"]:
        lines.append("    " + ", ".join(f"VKI_BE32(VK_FORMAT_{v})" for v in row) + ",")
    return "\n".join([*lines, "};", ""])


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vulkan_images.h"
    copyfile(HERE / header, link / header)
    (link / "vkimg_catalog.h").write_text(catalog(compiler))
    source = HERE / "format.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vulkan_images.a",
                           ((source, FORMAT_ROOTS, ()), (HERE / "views.vive", VIEW_ROOTS, (HERE / "views.vive",))))
