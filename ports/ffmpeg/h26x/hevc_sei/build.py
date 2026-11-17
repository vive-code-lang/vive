"""Build the HEVC SEI reader in the pinned FFmpeg decoder and parser."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-bsf=extract_extradata", "--enable-encoder=rawvideo",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_sei.h", "hevc_sei_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    messages = HERE / "messages.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_sei.h", "libvive_hevc_sei.a",
                           [(HERE / "framing.vive", ("hevc_sei_header",), ()),
                            (messages, ("hevc_sei_decode",), (messages,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, standalone, version3=False)
