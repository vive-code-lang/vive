from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registered_client import compare_public_client
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avformat/context"
ROOTS = (
    "format_name",
    "format_child",
    "format_class_next",
    "format_group_class_next",
    "format_group_child",
    "format_context_create",
    "format_stream_create",
    "format_group_create",
    "format_group_add",
    "format_disposition",
    "format_category",
    "format_io_policy",
)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_format_context.h", "format_context_bridge.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "context.vive"
    return archive_exports(out, native, runtime, cc, "vive_format_context.h", "libvive_format_context.a",
                           ((source, ROOTS, (source,)),))


package = Package(
    "format-context", "avformat/context/ffmpeg.patch", "libavformat/options", ROOTS, library,
    focused=compare_public_client(HERE / "check.c"),
)
