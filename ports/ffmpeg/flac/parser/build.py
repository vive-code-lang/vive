"""Build FFmpeg's registered FLAC parser with its checked streaming state machine."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build
from upstream.flac_build import CODECS, FORMATS

NAMES = ("flac_parser_step",)
FLAGS = ("--enable-parser=flac", "--enable-decoder=" + CODECS, "--enable-encoder=" + CODECS,
         "--enable-demuxer=" + FORMATS, "--enable-muxer=" + FORMATS + ",framecrc",
         "--enable-filter=aresample,aformat")
PROVIDER = NativeLibrary(HERE, "vive_flac_parser.h", "flac_parser_adapter.h",
                         "VIVE_FLAC_PARSER_LOCAL", "libvive_flac_parser.a",
                         ((HERE / "parser.vive", NAMES, ()),))


def library(out, core, native, cc, cflags=(), local_exports=False):
    return PROVIDER.build(out, core, native, cc, local_exports, flags=cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, feature="flac-parser",
                            unit="flac_parser", groups={"parser.vive": NAMES}, version3=False)
