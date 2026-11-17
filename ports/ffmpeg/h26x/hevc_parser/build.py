"""Build the Surface HEVC parser and HEVC picture-order calculation in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

PARSER = ("hevc_parse_packet", "hevc_slice_syntax")
ORDER = ("hevc_picture_order",)
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=hevc,framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_parser.h", "hevc_parser_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    parser = HERE / "parser.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_parser.h", "libvive_hevc_parser.a",
                           [(HERE / "framing.vive", ORDER, ()), (parser, PARSER, (parser,))],
                           flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
