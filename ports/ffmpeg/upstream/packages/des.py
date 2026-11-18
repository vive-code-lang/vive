"""Surface DES key schedule and cipher with FFmpeg's public block interface."""
from pathlib import Path

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/des"
ROOTS = ("av_des_key_bytes", "av_des_key", "av_des_blocks")


def library(out, native, cc, runtime):
    return archive_exports(out, native, runtime, cc, "vive_des.h", "libvive_des.a",
                           [(HERE / "cipher.vive", ROOTS, ())],
                           headers=(HERE / "des_adapter.h", HERE.parent / "overlap_view.h"),
                           generated_header=True)


package = Package("des", "avutil/des/ffmpeg.patch", "libavutil/des", ROOTS, library, ())
