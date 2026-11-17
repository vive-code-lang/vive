"""Checked TrueHD access-unit trimming with the shared MLP initialization state."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "bsf/truehd_core"
ROOTS = ("bsf_truehd_filter", "bsf_truehd_copy")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_bsf_truehd.h", "bsf_truehd_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "filter.vive"
    return archive_exports(out, native, runtime, cc, "vive_bsf_truehd.h", "libvive_truehd_core.a",
                           [(source, (*ROOTS, "bsf_truehd_checksum"), (source,))])


package = Package("truehd-core", "bsf/truehd_core/ffmpeg.patch", "libavcodec/bsf/truehd_core",
                  ROOTS, library, ("--enable-bsf=truehd_core", "--enable-parser=mlp",
                                   "--enable-demuxer=truehd", "--enable-muxer=truehd"))
