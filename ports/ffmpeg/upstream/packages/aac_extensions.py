"""Install the checked AAC dynamic-range, SBR signaling and fill reader."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "aac/extensions"


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_aac_extensions.h", "aac_extensions_adapter.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "extension.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_aac_extensions.h", "libvive_aac_extensions.a",
                           ((source, ("aac_ext_faac", "aac_ext_payload"), (source,)),))


package = Package("aac-extensions", "aac/extensions/ffmpeg.patch", "libavcodec/aac/aacdec",
                  ("aac_ext_payload",), library, ("--enable-decoder=aac,aac_fixed,aac_latm",))
