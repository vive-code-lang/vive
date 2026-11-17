"""The public FFmpeg logger, its terminal presentation and message catalogs."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
WORKERS = {
    "format": ("avlog_parts", "avlog_join"),
    "default": ("avlog_filter", "avlog_history", "avlog_emit"),
    "terminal": ("avlog_terminal", "avlog_present"),
    "routing": ("avlog_route", "avlog_once", "avlog_request"),
}
ROOTS = tuple(root for names in WORKERS.values() for root in names)


def write_catalog(compiler, link):
    data = {key: bytes(values).split(b"\0")[:-1]
            for key, _, values in checked_tables(compiler, HERE / "catalog.vive")}
    levels = ", ".join(map(c_string, data["log_levels"]))
    feature, sample = (c_string(raw) for raw in data["log_requests"])
    repeat, = data["log_repeat"]
    (link / "vive_log_data.h").write_text(
        "#ifndef VIVE_LOG_DATA_H\n#define VIVE_LOG_DATA_H\n"
        f"static const char *const vive_level_names[] = {{{levels}}};\n"
        f"static const char vive_feature_message[] = {feature};\n"
        f"static const char vive_sample_message[] = {sample};\n"
        f"static const char vive_repeat_format[] = {c_string(repeat)};\n#endif\n")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("vive_logging.h", "routing_api.h"):
        shutil.copyfile(HERE / header, link / header)
    write_catalog(compiler, link)
    groups = []
    for module, names in WORKERS.items():
        source = HERE / (module + ".vive")
        roots = (*names, "avlog_utf16") if module == "terminal" else names
        groups.append((source, roots, (source,)))
    return archive_exports(link, compiler, runtime, cc, "vive_logging.h", "libvive_logging.a", groups)
