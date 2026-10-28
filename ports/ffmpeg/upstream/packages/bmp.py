from bmp.build import DECODER, ENCODER, PARSER, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


def roots(groups):
    return tuple(name for group in groups.values() for name in group)


package = Package(
    feature="bmp",
    patch="bmp/ffmpeg.patch",
    caller="libavcodec/bmp_parser",
    roots=roots(PARSER),
    additional_callers=(("libavcodec/bmp", roots(DECODER)),
                        ("libavcodec/bmpenc", roots(ENCODER))),
    library=library,
    native_options=("--enable-parser=bmp", "--enable-decoder=bmp", "--enable-encoder=bmp"),
)
