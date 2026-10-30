"""Register checked AMR frame splitting with FFmpeg's shared frame buffer."""
from amr_parser.build import ENTRIES, FLAGS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(
    feature='amr-parser', patch='amr_parser/ffmpeg.patch', caller='libavcodec/amr_parser',
    roots=ENTRIES, library=library, native_options=tuple(FLAGS),
)
