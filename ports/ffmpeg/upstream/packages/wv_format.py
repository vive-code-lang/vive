from wavpack.format.build import ROOTS, format_archive
from . import Package

package = Package(
    feature="wv-format",
    patch="wavpack/format/registered.patch",
    caller="libavformat/wvdec",
    roots=tuple(root for group in ROOTS.values() for root in group),
    library=format_archive,
    native_options=("--enable-demuxer=wv",),
)
