"""Register the shared MPEG-4 ADTS codec header reader."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "aac/adts"
ROOTS = ("aac_adts_header",)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_adts_header.h", "adts_header_adapter.h", "adts_frame_adapter.h"):
        copyfile(HERE / header, out / header)
    return archive_exports(out, compiler, runtime, cc, "vive_adts_header.h", "libvive_aac_adts_header.a",
                           ((HERE / "header.vive", ROOTS, ()),
                            (HERE / "frame.vive", ("aac_adts_frame",), (HERE / "frame.vive",))))


package = Package("aac-adts-header", "aac/adts/ffmpeg.patch", "libavcodec/adts_header", ROOTS, library,
                  ("--enable-parser=aac", "--enable-decoder=aac",),
                  additional_callers=(("libavcodec/aac/aacdec", ("aac_adts_frame",)),))
