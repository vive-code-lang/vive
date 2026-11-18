"""Wideband Single-bit Data container for packed MSB-first DSD."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "wsd"
ROOTS = ("wsd_probe", "wsd_header", "wsd_text")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "wsd_exports.h", out / "wsd_exports.h")
    copyfile(HERE / "host.h", out / "wsd_registered.h")
    source = HERE / "reader.vive"
    return archive_exports(out, native, runtime, cc, "wsd_exports.h", "libvive_wsd.a",
                           [(source, ROOTS, (source,))])


package = Package("wsd", "wsd/ffmpeg.patch", "libavformat/wsddec", ROOTS, library,
                  ("--enable-demuxer=wsd", "--enable-decoder=dsd_msbf"))
