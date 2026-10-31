from wavpack.encoder.build import encoder_archive
from . import Package

package = Package(
    feature="wavpack-encode",
    patch="wavpack/encoder/registered.patch",
    caller="libavcodec/wavpackenc",
    roots=("wv_block_extra_info", "wv_block_preamble", "wv_close_work_planes",
           "wv_copy_saved_samples", "wv_encode_words", "wv_encoder_frame",
           "wv_encoder_profile", "wv_entropy_record", "wv_fill_input",
           "wv_history_record", "wv_joint_samples", "wv_pack_extra_float",
           "wv_pack_extra_integer", "wv_prepare_joint", "wv_prime_words",
           "wv_save_originals", "wv_scan_float", "wv_scan_integer",
           "wv_search_planes", "wv_search_score", "wv_term_planes", "wv_term_weights"),
    library=encoder_archive,
    native_options=("--enable-encoder=wavpack",),
)
