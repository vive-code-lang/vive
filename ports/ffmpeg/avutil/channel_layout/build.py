"""Register the checked channel catalogs, parsers, formatting and layouts."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
MODULES = {
    "names": ("parse", "text"),
    "layout": ("at", "index", "valid", "subset", "compare", "ambi_order", "retype"),
    "query": ("index_string", "standard_lookup", "mask_count", "setup_map", "populate", "copy_entries"),
    "lifetime": ("uninit", "copy", "custom", "apply", "standard_next", "can_print", "print_length"),
    "describe": ("describe",),
    "parse": ("from_text", "join"),
}
ROOTS = tuple("channel_" + name for names in MODULES.values() for name in names)


def catalog_header(native):
    data = {name: values for name, _, values in checked_tables(native, HERE / "catalog.vive")}
    channels = bytes(data["channel_catalog"])
    lines = ["typedef struct { char name[8], detail[32]; } ViveChannelLabel;",
             "static const ViveChannelLabel channel_names[] = {"]
    i = 0
    while i < len(channels):
        channel = channels[i]
        end = channels.index(0, i + 1)
        stop = channels.index(0, end + 1)
        lines.append(f"    [{channel}] = {{ {c_string(channels[i+1:end])}, {c_string(channels[end+1:stop])} }},")
        i = stop + 1
    lines.extend(("};", "static const ViveChannelLabel channel_special[] = {"))
    names = iter(bytes(data["channel_special"]).split(b"\0")[:-1])
    for name in names:
        detail = next(names)
        lines.append(f"    {{ {c_string(name)}, {c_string(detail)} }},")
    std = bytes(data["channel_standard_names"]).split(b"\0")[:-1]
    lines.extend(("};", f"static const char standard_names[][{max(map(len, std)) + 1}] = {{"))
    lines.extend(f"    {c_string(name)}," for name in std)
    lines.extend(("};", "static const AVChannelLayout standard_layouts[] = {"))
    for mask in data["channel_standard_masks"]:
        lines.append(f"    {{ .order = AV_CHANNEL_ORDER_NATIVE, .nb_channels = {mask.bit_count()}, .u.mask = UINT64_C(0x{mask:x}) }},")
    lines.extend(("};", "static const char *const layout_fragments[] = {"))
    lines.extend(f"    {c_string(word)}," for word in bytes(data["channel_fragments"]).split(b"\0")[:-1])
    return "\n".join(lines + ["};", ""])


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    (link / "channel_catalog.h").write_text(catalog_header(compiler))
    shutil.copyfile(HERE / "vive_channels.h", link / "vive_channels.h")
    groups = []
    for module, names in MODULES.items():
        source = HERE / (module + ".vive")
        groups.append((source, tuple("channel_" + n for n in names),
                       (source,) if module in ("lifetime", "describe", "parse") else ()))
    return archive_exports(link, compiler, runtime, cc, "vive_channels.h", "libvive_channels.a", groups)
