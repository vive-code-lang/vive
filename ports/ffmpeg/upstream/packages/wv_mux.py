from wavpack.mux.build import mux_archive
from . import Package

package = Package(
    feature="wv-mux",
    patch="wavpack/mux/registered.patch",
    caller="libavformat/wvenc",
    roots=("wv_mux_packet", "wv_mux_trailer"),
    library=mux_archive,
    native_options=("--enable-muxer=wv",),
)
