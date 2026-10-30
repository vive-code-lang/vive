"""Register the checked narrowband and wideband AMR format operations."""
from amr.build import ENTRIES, FLAGS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(
    feature='amr', patch='amr/ffmpeg.patch', caller='libavformat/amr', roots=ENTRIES,
    library=library, native_options=tuple(FLAGS),
)
