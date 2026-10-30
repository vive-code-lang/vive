"""Register checked field unpacking in both AMR decoders."""
from amr_bits.build import ENTRIES, FLAGS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(
    feature='amr-bits', patch='amr_bits/ffmpeg.patch', caller='libavcodec/amrnbdec',
    additional_callers=(('libavcodec/amrwbdec', ENTRIES),), roots=ENTRIES,
    library=library, native_options=tuple(FLAGS),
)
