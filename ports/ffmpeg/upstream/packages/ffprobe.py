"""Registered report controller, projections and text formatters for FFprobe."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "probe/registered"

GROUPS = {
    "sections": (
        "ffprobe_read_plan", "ffprobe_media_section", "ffprobe_mark_section",
        "ffprobe_resolve_sections", "ffprobe_wants_key",
    ),
    "read": ("ffprobe_packets",),
    "file": ("ffprobe_report",),
    "entries": (
        "ffprobe_entries", "ffprobe_formatter", "ffprobe_dump_format", "ffprobe_filename",
        "ffprobe_codec_option", "ffprobe_optional_option",
    ),
    "containers": (
        "ffprobe_tags", "ffprobe_chapters", "ffprobe_container", "ffprobe_programs", "ffprobe_groups",
    ),
    "records": (
        "ffprobe_record_packet", "ffprobe_record_frame", "ffprobe_record_subtitle",
        "ffprobe_record_prefix",
    ),
    "streams": ("ffprobe_stream_record", "ffprobe_stream_list", "ffprobe_stream_dispositions"),
    "intervals": ("ffprobe_parse_interval", "ffprobe_seek_target", "ffprobe_intervals", "ffprobe_ranges"),
    "inventory": ("ffprobe_version", "ffprobe_libraries", "ffprobe_pixels", "ffprobe_error"),
    "components": ("ffprobe_component_report",),
    "document": ("ffprobe_document",),
    "sidedata": ("ffprobe_side_packet", "ffprobe_side_frames"),
    "listing": ("ffprobe_list_sections",),
    "logs": ("ffprobe_capture_log", "ffprobe_clear_logs", "ffprobe_logs"),
    "input": ("ffprobe_input_open", "ffprobe_input_close"),
}

TEXT_CORE = {
    "format_context": ("ffprobe_format_context_lookup", "ffprobe_format_context_open",
                       "ffprobe_format_context_writer", "ffprobe_format_context_close"),
    "text_core": ("ffprobe_text_section", "ffprobe_text_field", "ffprobe_text_utf8"),
    "text_core_data": ("ffprobe_text_dump", "ffprobe_text_hash"),
    "text_core_values": ("ffprobe_value_rational", "ffprobe_value_timestamp", "ffprobe_value_quantity"),
}

WRITER_ROOTS = {
    "mermaid": ("ffprobe_mermaid_document", "ffprobe_mermaid_opening", "ffprobe_mermaid_closing", "ffprobe_mermaid_field"),
    "default": ("ffprobe_line_section", "ffprobe_line_field"),
    "ini": ("ffprobe_line_section", "ffprobe_line_field"),
    "compact": ("ffprobe_line_options", "ffprobe_line_section", "ffprobe_line_field"),
    "flat": ("ffprobe_line_options", "ffprobe_line_section", "ffprobe_line_field"),
    "json": ("ffprobe_writer_json_section", "ffprobe_writer_json_field"),
    "xml": ("ffprobe_writer_xml_section", "ffprobe_writer_xml_field"),
}

FOREIGN_MODULES = {
    "entries": ("sections",),
    "containers": ("output", "section"),
    "inventory": ("output", "section"),
    "records": ("output",),
    "streams": ("output",),
    "components": ("output",),
    "document": ("section",),
    "logs": ("output", "section"),
    "sidedata": ("sidedata_events", "sidedata_hdr", "sidedata_dovi_grain", "output"),
    "line_formats": ("structured",),
    "mermaid": ("structured",),
}

OBJECTS = ("fftools/ffprobe", "fftools/textformat/avtextformat", "fftools/textformat/tw_stdout",
           "fftools/textformat/tw_avio", "fftools/textformat/tw_buffer") + tuple(
    "fftools/textformat/tf_" + name for name in WRITER_ROOTS
)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    modules = {**GROUPS, **TEXT_CORE, "structured": WRITER_ROOTS["json"] + WRITER_ROOTS["xml"],
               "line_formats": WRITER_ROOTS["compact"], "mermaid": WRITER_ROOTS["mermaid"]}
    exports = []
    for name, roots in modules.items():
        source = HERE / (name + ".vive")
        grants = [source, *(HERE / (dep + ".vive") for dep in FOREIGN_MODULES.get(name, ()))]
        if name == "text_core_values":
            grants.append(runtime.parent / "std/ambient_f64.vive")
        exports.append((source, roots, grants))
    return archive_exports(out, compiler, runtime, cc, "vive_ffprobe.h", "libvive_ffprobe.a", exports)


package = Package(
    "ffprobe", "probe/registered/ffmpeg.patch", "fftools/ffprobe", sum(GROUPS.values(), ()), library, (),
    additional_callers=(("fftools/textformat/avtextformat", sum(TEXT_CORE.values(), ())),) + tuple(
        ("fftools/textformat/tf_" + writer, roots) for writer, roots in WRITER_ROOTS.items()
    ),
)
