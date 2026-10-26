"""Checked exports needed by the FILE adapter. The FLAC frame/reader is shared."""

MODULES = {
    "selection": ("ogg_register",),
    "page": ("ogg_page_step", "ogg_piece", "ogg_stream_page", "ogg_mux_page"),
    "batch": ("ogg_batch_init", "ogg_batch_add", "ogg_batch_seal"),
    "flac": (
        "ogg_flac_select", "ogg_flac_chain", "ogg_flac_packet", "ogg_flac_finish", "ogg_flac_shape",
        "ogg_flac_range", "ogg_flac_pcm_footer", "ogg_flac_earlier", "ogg_stream_serial",
        "ogg_flac_native_metadata", "ogg_flac_write_ident", "ogg_flac_comment_plan", "ogg_flac_comment",
        "ogg_flac_comment_mode",
    ),
}
