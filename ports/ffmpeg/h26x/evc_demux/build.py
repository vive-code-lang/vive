"""Build the EVC raw demuxer in FFmpeg's registered tools."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("evc_demux_probe", "evc_demux_header", "evc_demux_packet", "evc_demux_close")
FLAGS = ("--enable-parser=evc", "--enable-demuxer=evc,mov", "--enable-muxer=mov,mp4,crc,framecrc",
         "--enable-bsf=evc_frame_merge,extract_extradata")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_evc_demux.h", "evc_demux_adapter.h"):
        copyfile(HERE / name, out / name)
    src = HERE / "demux.vive"
    return archive_exports(out, native, runtime, cc, "vive_evc_demux.h", "libvive_evc_demux.a",
                           [(src, ROOTS, (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
