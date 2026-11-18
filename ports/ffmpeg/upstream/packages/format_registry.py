from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avformat/registry"
ROOTS = (
    "registry_extension_filename",
    "registry_extension_url",
    "registry_output_choose",
    "registry_input_find",
    "registry_probe_scan",
    "registry_codec_choose",
    "registry_probe_buffer",
)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_format_registry.h", "format_registry_bridge.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "selection.vive"
    return archive_exports(out, native, runtime, cc, "vive_format_registry.h", "libvive_format_registry.a",
                           ((source, ROOTS, (source,)),))


package = Package("format-registry", "avformat/registry/ffmpeg.patch", "libavformat/format", ROOTS, library)
