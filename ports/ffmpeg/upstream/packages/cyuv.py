from cyuv.build import GROUPS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(
    feature="cyuv",
    patch="cyuv/ffmpeg.patch",
    caller="libavcodec/cyuv",
    roots=GROUPS["cyuv.vive"],
    library=library,
    native_options=("--enable-decoder=cyuv,aura", "--enable-demuxer=avi"),
)
