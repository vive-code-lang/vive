from aiff.build import install_metadata
from . import Package

package = Package(
    feature="aiff-metadata",
    patch="aiff/metadata.patch",
    caller="libavformat/aiffenc",
    roots=("aiff_write_metadata",),
    library=install_metadata,
    native_options=("--enable-muxer=aiff", "--enable-demuxer=aiff"),
)
