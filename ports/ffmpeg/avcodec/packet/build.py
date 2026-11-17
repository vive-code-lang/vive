"""Build the checked AVPacket workers and its static side-data names."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = {
    "abi": ("packet_defaults",),
    "packet": ("packet_alloc", "packet_unref", "packet_free", "packet_new", "packet_from_data",
               "packet_shrink", "packet_grow", "packet_properties", "packet_ref", "packet_clone",
               "packet_move", "packet_own", "packet_rescale"),
    "side": ("packet_name_index", "packet_side_lookup", "packet_side_add", "packet_side_new",
             "packet_side_free", "packet_side_remove", "packet_side_shrink", "packet_prft"),
    "dictionary": ("packet_pack", "packet_unpack"),
    "list": ("packet_list_put", "packet_list_get", "packet_list_free", "packet_fifo_transfer"),
    "bytes": ("packet_copy_bytes", "packet_zero_bytes"),
}
DEPENDENCIES = {
    "abi": ("abi",), "packet": ("packet", "side", "abi"), "side": ("side", "abi"),
    "dictionary": ("dictionary", "abi"), "list": ("list", "packet", "side", "abi"), "bytes": (),
}


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_packet.h", link / "vive_packet.h")
    rows = [f"    [AV_{name.upper()}] = {c_string(label)},"
            for name, _, label in checked_tables(compiler, HERE / "names.vive")]
    (link / "packet_names.h").write_text("static const char *const vive_packet_names[AV_PKT_DATA_NB] = {\n"
                                         + "\n".join(rows) + "\n};\n")
    fields = [(name.removeprefix("field_"), *values)
              for name, _, values in checked_tables(compiler, HERE / "fields.vive")]
    macros = {}
    for kind, label in enumerate(("ZERO", "STAMP", "POSITION", "RATIONAL")):
        macros[label] = [name for name, role, _ in fields if role == kind]
    for kind, label in ((1, "PROPERTIES"), (2, "EMPTY_PROPERTIES")):
        macros[label] = [name for name, _, role in fields if role == kind]
    (link / "packet_fields.h").write_text("".join(
        f"#define PACKET_{group}(F) " + " ".join(f"F({name})" for name in members) + "\n"
        for group, members in macros.items()))
    groups = [(HERE / f"{module}.vive", roots, [HERE / f"{dep}.vive" for dep in DEPENDENCIES[module]])
              for module, roots in ROOTS.items()]
    return archive_exports(link, compiler, runtime, cc, "vive_packet.h", "libvive_avpacket.a", groups)
