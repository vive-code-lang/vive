"""Project checked codec catalog records into FFmpeg's static ABI."""
from pathlib import Path
import shutil
import struct

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("cx_media_flags", "cx_allocate", "cx_free", "cx_name", "cx_child", "cx_child_class", "cx_category")


def real(bits):
    return struct.unpack(">d", bits.to_bytes(8, "big"))[0].hex()


def signed(bits):
    if bits == 1 << 63:
        return "INT64_MIN"
    return str(bits - (1 << 64) if bits >> 63 else bits)


def catalog(native, group, numbers):
    struct_name = {"context": "AVCodecContext", "subtitle": "AVSubtitleRect"}[group]
    sections = []
    for key, _, value in checked_tables(native, HERE / f"{group}_catalog.vive"):
        index, field, kind, initial, lo, hi, flags, guard = key.removeprefix(group + "_r").split("__")
        name, help_text, unit, _ = bytes(value[1:]).split(b"\x00")
        presence = value[0]
        help_text = c_string(help_text) if presence & 1 else "NULL"
        unit = c_string(unit) if presence & 2 else "NULL"
        offset = "0" if field == "constant" else f"offsetof({struct_name}, {field})"
        if initial == "null":
            member, number = ("arr" if kind.endswith("_array") else "str"), "NULL"
        elif initial.startswith("real_"):
            member, number = "dbl", real(numbers[initial])
        else:
            member, number = "i64", signed(numbers[initial])
        type_name = "AV_OPT_TYPE_" + kind.removesuffix("_array").upper()
        if kind.endswith("_array"):
            type_name += " | AV_OPT_TYPE_FLAG_ARRAY"
        entry = (f"    {{.name={c_string(name)}, .help={help_text}, .offset={offset}, .type={type_name}, "
                 f".default_val={{.{member}={number}}}, .min={real(numbers[lo])}, .max={real(numbers[hi])}, "
                 f".flags={numbers[flags]}, .unit={unit}}},")
        if guard != "always":
            entry = f"#if {guard.upper()}\n{entry}\n#endif"
        sections.append((int(index), entry))
    entries = "\n".join(entry for _, entry in sorted(sections))
    return f"static const AVOption cx_{group}_options[] = {{\n{entries}\n    {{0}}\n}};\n"


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_options.h", link / "vive_codec_options.h")
    numbers = {name.removeprefix("number_"): values[0]
               for name, _, values in checked_tables(compiler, HERE / "numbers.vive")}
    labels = [f"#define CX_{name.upper()} {c_string(data)}"
              for name, _, data in checked_tables(compiler, HERE / "classes.vive")]
    catalogs = [catalog(compiler, group, numbers) for group in ("context", "subtitle")]
    (link / "codec_options_catalog.h").write_text("\n".join(labels + catalogs))
    source = HERE / "context.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_options.h", "libvive_codec_options.a",
                           [(source, ROOTS, (source,))])
