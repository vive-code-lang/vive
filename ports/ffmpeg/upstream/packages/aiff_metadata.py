from aiff.build import metadata_library
from . import Package

package = Package(
    feature="aiff-metadata",
    patch="aiff/metadata.patch",
    caller="libavformat/aiffenc",
    roots=("aiff_write_metadata",),
    library=metadata_library,
    native_options=("--enable-muxer=aiff", "--enable-demuxer=aiff"),
)
