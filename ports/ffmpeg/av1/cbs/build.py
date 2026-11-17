"""Build the codec and MOV instances of the AV1 coded-bitstream reader and writer."""
from pathlib import Path
from cbs.instances import archive

HERE = Path(__file__).resolve().parent
FIELDS = ("cbs_av1_field_read", "cbs_av1_field_write")
SUBEXP = ("cbs_av1_sub_read", "cbs_av1_sub_write")
INPUT = ("cbs_av1_split", "cbs_av1_read_unit")
OUTPUT = ("cbs_av1_write_unit", "cbs_av1_assemble", "cbs_av1_place_payload")
STATE = ("cbs_av1_release", "cbs_av1_tile_shift", "cbs_av1_relative", "cbs_av1_metadata_drop")
READ = (FIELDS[0], SUBEXP[0], *INPUT, *STATE[:-1])
ROOTS = (*FIELDS, *SUBEXP, *INPUT, *OUTPUT, *STATE)


def library(out, compiler, cc, runtime):
    adapters = ("cbs_av1_fields_host.h", "cbs_av1_reader_api.h", "cbs_av1_reader_host.h",
                "cbs_av1_writer_api.h", "cbs_av1_writer_host.h", "cbs_av1_state_api.h", "cbs_av1_state_host.h")
    groups = [(HERE / "fields.vive", FIELDS, ())]
    for name, roots in (("subexp", SUBEXP), ("reader", INPUT), ("writer", OUTPUT), ("state", STATE)):
        module = HERE / (name + ".vive")
        groups.append((module, roots, (module,)))
    return archive(out, compiler, runtime, cc, HERE, "cbs_av1_fields_api.h", adapters,
                   "libvive_cbs_av1.a", groups, format_roots=READ)
