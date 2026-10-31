from wavpack.decoder.build import decoder_archive
from . import Package

package = Package(
    feature="wavpack-decode",
    patch="wavpack/decoder/registered.patch",
    caller="libavcodec/wavpack",
    roots=("wv_close_state", "wv_decode_status", "wv_dsd_copy", "wv_dsd_fast", "wv_dsd_high",
           "wv_flush_state", "wv_open_pool", "wv_packet_view", "wv_plane_extent", "wv_receive",
           "wv_render_planes", "wv_require_block", "wv_reset_buffers", "wv_scan_fields",
           "wv_setup_frame"),
    configured_roots=(("HAVE_THREADS", "wv_copy_thread"),),
    library=decoder_archive,
    native_options=("--enable-decoder=wavpack",),
)
