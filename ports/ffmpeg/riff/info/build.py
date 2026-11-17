"""Build RIFF LIST/INFO I/O, tag framing and the public metadata conversion table."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
READ = ("riff_info_read",)
WRITE = ("riff_chunk_begin", "riff_chunk_end", "riff_info_tag", "riff_info_write")


def library(out, native, cc, runtime):
    include = out / "riff_info"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("abi.h", "read_host.h", "write_host.h"):
        copyfile(HERE / name, include / name)
    tables = {name: bytes(values) for name, _, values in checked_tables(native, HERE / "tables.vive")}
    keys = tables["riff_info_order"]
    order = [c_string(keys[i:i + 4]) for i in range(0, len(keys), 4)]
    (include / "order.h").write_text("static const char riff_info_keys[][5] = {\n    " +
                                    ",\n    ".join(order) + "\n};\n")
    names = iter(tables["riff_info_conversion"].split(b"\0")[:-1])
    fields = [f"    {{ {c_string(key)}, {c_string(value)} }}," for key, value in zip(names, names, strict=True)]
    (include / "conversion.h").write_text("\n".join(["const AVMetadataConv ff_riff_info_conv[] = {",
                                                      *fields, "    { NULL, NULL }", "};", ""]))
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"),))
              for name, roots in (("read", READ), ("write", WRITE))]
    return archive_exports(out, native, runtime, cc, "riff_info/abi.h", "libvive_riff_info.a", groups)
