"""Register checked speech field unpacking and adaptive pitch reconstruction."""
from amr_bits.build import FLAGS, NB_PITCH, UNPACK, WB_PITCH, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(
    feature='amr-bits', patch='amr_bits/ffmpeg.patch', caller='libavcodec/amrnbdec',
    additional_callers=(('libavcodec/amrwbdec', UNPACK + WB_PITCH),), roots=UNPACK + NB_PITCH,
    library=library, native_options=tuple(FLAGS),
)
