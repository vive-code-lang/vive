"""Build the registered ST 436 caption converters and HDMV PGS frame merger."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ENCODE = ("caption_rate", "caption_layout", "caption_encode")
DECODE = ("caption_decode",)
PGS = ("pgs_merge",)
FILTERS = ("eia608_to_smpte436m", "smpte436m_to_eia608", "pgs_frame_merge")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    captions = HERE / "captions.vive"
    pgs = HERE / "pgs.vive"
    return archive_exports(out, native, runtime, cc, "vive_subtitle_transport.h",
                           "libvive_subtitle_transport.a",
                           ((captions, ENCODE + DECODE, ()), (pgs, PGS, (pgs,))))
