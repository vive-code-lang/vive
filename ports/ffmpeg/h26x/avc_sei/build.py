"""Build AVC supplemental enhancement message parsing into FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

GROUPS = {"messages.vive": ("avc_sei_reset", "avc_sei_decode", "avc_sei_stereo"),
          "timing.vive": ("avc_sei_timing",)}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_avc_sei.h", "avc_sei_adapter.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / name, roots, (HERE / name,)) for name, roots in GROUPS.items()]
    return archive_exports(out, native, runtime, cc, "vive_avc_sei.h", "libvive_avc_sei.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, standalone, unit="h264_sei", groups=GROUPS, version3=False)
