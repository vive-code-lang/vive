"""Build the checked libavformat input and packet-reading workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {
    "open": ("demux_open_input", "demux_open_close", "demux_open_force_codec", "demux_open_probe_packet"),
    "fields": ("demux_fields_frame_duration", "demux_fields_delay_guessed", "demux_fields_compute",
               "demux_fields_ts_samples"),
    "fields_queue": ("dmq_next", "dmq_select", "dmq_insert", "dmq_reorder", "dmq_timestamps", "dmq_durations"),
    "read": ("demux_read_close_codec", "demux_read_internal", "demux_read_frame"),
    "read_parser": ("demux_read_parser_packet",),
    "duration": ("demux_duration_estimate",),
    "chapters": ("demux_chapters_end",),
    "rates": ("demux_rates_standard", "demux_rates_unreliable", "demux_rates_add", "demux_rates_calculate",
              "demux_rates_accumulate", "demux_rates_best"),
    "finish": ("demux_finish_finish", "demux_finish_cleanup"),
    "discover": ("demux_discover_stream_info",),
    "extradata": ("demux_extra_extract", "demux_extra_parameters"),
    "codecinfo": ("demux_codec_reason",),
    "clock": ("demux_clock_wrap",),
    "intake": ("demux_intake_buffer", "demux_intake_read"),
}
ROOTS = tuple(root for group in GROUPS.values() for root in group)


def library(out, native, cc, runtime):
    headers = out / "format_demux"
    headers.mkdir(exist_ok=True, parents=True)
    groups = []
    cast = runtime.parent / "std/native/float_to_int.vive"
    dependencies = {
        "intake": ("clock",), "codecinfo": ("open",), "read": ("open",),
        "discover": ("open", "codecinfo", "extradata", "discover_packet"),
    }
    for family, roots in GROUPS.items():
        for suffix in ("_abi.h", "_host.h"):
            copyfile(HERE / (family + suffix), headers / (family + suffix))
        source = HERE / (family + ".vive")
        extra = dependencies.get(family, ())
        grants = (source, *(HERE / (name + ".vive") for name in extra))
        if family == "duration":
            grants += (cast,)
        groups.append((source, roots, grants))
    (headers / "abi.h").write_text("".join(f'#include "{family}_abi.h"\n' for family in GROUPS))
    return archive_exports(out, native, runtime, cc, "format_demux/abi.h", "libvive_format_demux.a", groups,
                           asm_modules={HERE / "duration.vive": (cast,)})
