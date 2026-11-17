"""FFmpeg's shared generic-to-native metadata key conversion."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avformat/metadata"
ROOTS = tuple("format_metadata_" + name for name in ("equal", "convert", "context"))


def library(out, native, cc, runtime):
    headers = out / "format_metadata"
    headers.mkdir(parents=True, exist_ok=True)
    for header in ("abi.h", "host.h"):
        shutil.copyfile(HERE / header, headers / header)
    source = HERE / "convert.vive"
    return archive_exports(out, native, runtime, cc, "format_metadata/abi.h",
                           "libvive_format_metadata.a", [(source, ROOTS, (source,))])


package = Package("format-metadata", "avformat/metadata/ffmpeg.patch", "libavformat/metadata",
                  ROOTS, library, ())
