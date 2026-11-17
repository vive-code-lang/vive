"""Build the checked libavformat stream, program and context services."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import c_string, checked_tables

HERE = Path(__file__).resolve().parent
GROUPS = {
    "select": (
        "format_select_group_name", "format_select_program", "format_select_add",
        "format_select_next_program", "format_select_default_stream", "format_select_best",
        "format_select_decoder",
    ),
    "lifetime": (
        "format_lifetime_free_stream", "format_lifetime_free_group", "format_lifetime_remove_stream",
        "format_lifetime_remove_group", "format_lifetime_flush", "format_lifetime_free_context",
        "format_lifetime_clone",
    ),
    "specifier": ("format_specifier_match",),
    "timing": (
        "format_timing_aspect", "format_timing_rate", "format_timing_transfer",
        "format_timing_codec_timebase", "format_timing_set_pts",
    ),
    "io": (
        "format_io_copy_lists", "format_io_intra_only", "format_io_set_url",
        "format_io_check_url", "format_io_close",
    ),
}
ROOTS = tuple(proc for group in GROUPS.values() for proc in group)


def library(out, native, cc, runtime):
    headers = out / "format_core"
    headers.mkdir(parents=True, exist_ok=True)
    tables = {name: bytes(data) for name, _, data in checked_tables(native, HERE / "select.vive")}
    titles = tables["format_group_title_data"].split(b"\0")[:-1]
    strings = "".join(f"    {c_string(title)},\n" for title in titles)
    (headers / "group_titles.h").write_text(
        "static const char *const format_group_titles[] = {\n    NULL,\n" + strings + "};\n")
    groups = []
    for name, procedures in GROUPS.items():
        for suffix in ("_abi.h", "_host.h"):
            copyfile(HERE / (name + suffix), headers / (name + suffix))
        source = HERE / (name + ".vive")
        grants = (source, runtime.parent / "std/ambient_f64.vive") if name == "timing" else (source,)
        groups.append((source, procedures, grants))
    (headers / "abi.h").write_text("".join(f'#include "{name}_abi.h"\n' for name in GROUPS))
    return archive_exports(out, native, runtime, cc, "format_core/abi.h", "libvive_format_core.a", groups)
