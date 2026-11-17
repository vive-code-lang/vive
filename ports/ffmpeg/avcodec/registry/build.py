"""Project checked codec descriptors and public profile arrays into their stable ABI."""
from collections import defaultdict
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("creg_compare", "creg_find", "creg_named", "creg_next", "creg_type")


def guarded(text, condition):
    return text if condition == "always" else f"#if {condition.upper()}\n{text}\n#endif"


def descriptors(compiler):
    order, by_name, entries = [], [], []
    for symbol, _, image in sorted(checked_tables(compiler, HERE / "descriptors.vive")):
        _, codec, media, traits, profiles, guard = symbol.split("__")
        name, long_name, mime, _ = bytes(image).split(b"\x00")
        suffix = codec.removeprefix("codec_")
        index = "CREG_INDEX_" + suffix.upper()
        order.append(guarded(f"    {index},", guard))
        by_name.append((name, guarded(f"    {{{index}, {len(name)}}},", guard)))
        props = traits.removeprefix("p_").split("_and_")
        flags = "0" if props == ["none"] else " | ".join("AV_CODEC_PROP_" + p.upper() for p in props)
        mimes = ("(const char *const[]){" + ", ".join(map(c_string, mime.split())) + ", NULL}") if mime else "NULL"
        group = profiles.removeprefix("profiles_")
        table = f"NULL_IF_CONFIG_SMALL(ff_{group}_profiles)" if group != "none" else "NULL"
        entry = (f"    {{.id=AV_CODEC_ID_{suffix.upper()}, .type=AVMEDIA_TYPE_{media.upper()}, "
                 f".name={c_string(name)}, .long_name=NULL_IF_CONFIG_SMALL({c_string(long_name)}), "
                 f".props={flags}, .mime_types={mimes}, .profiles={table}}},")
        entries.append(guarded(entry, guard))
    return "\n".join(["enum {", *order, "    CREG_COUNT", "};",
                       "static const AVCodecDescriptor creg_records[CREG_COUNT] = {", *entries, "};",
                       "static const struct { size_t row, length; } creg_names[CREG_COUNT] = {",
                       *[entry for _, entry in sorted(by_name)], "};", ""])


def profile_tables(compiler):
    groups = defaultdict(list)
    for symbol, _, label in checked_tables(compiler, HERE / "profiles.vive"):
        group, order, value = symbol.removeprefix("profile_list_").split("__")
        item = f"    {{ AV_PROFILE_{value.removeprefix('value_').upper()}, {c_string(label)} }},"
        groups[group].append((order, item))
    lines = []
    for group, entries in sorted(groups.items()):
        lines.extend([f"const AVProfile ff_{group}_profiles[] = {{", *[item for _, item in sorted(entries)],
                      "    { AV_PROFILE_UNKNOWN },", "};"])
    return "\n".join(lines) + "\n"


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_registry.h", link / "vive_codec_registry.h")
    (link / "codec_registry_rows.h").write_text(descriptors(compiler))
    (link / "codec_profile_rows.h").write_text(profile_tables(compiler))
    source = HERE / "lookup.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_registry.h", "libvive_codec_registry.a",
                           [(source, ROOTS, (source,))])
