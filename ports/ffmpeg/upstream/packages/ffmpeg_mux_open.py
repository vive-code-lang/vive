from fftools.command_package import command_package


package = command_package("mux_open", "ffmpeg_mux_init", {
    "attachments": (
        "ffmpeg_mo_attachments",
    ),
    "codec_selection": (
        "ffmpeg_mo_choose_encoder",
        "ffmpeg_mo_matrix",
        "ffmpeg_mo_format_in_list",
        "ffmpeg_mo_choose_pixel_format",
    ),
    "defaults": (
        "ffmpeg_mo_bitexact",
        "ffmpeg_mo_preset_line",
        "ffmpeg_mo_find_preset",
        "ffmpeg_mo_allocate_stream",
        "ffmpeg_mo_allocate_file",
    ),
    "formats": (
        "ffmpeg_mo_parse_pixel_format",
    ),
    "groups": (
        "ffmpeg_mo_group_serialize",
        "ffmpeg_mo_group_index",
        "ffmpeg_mo_group_map",
        "ffmpeg_mo_group_parse",
        "ffmpeg_mo_groups",
    ),
    "iamf": (
        "ffmpeg_mo_iamf_layers",
        "ffmpeg_mo_iamf_submixes",
    ),
    "keyframes": (
        "ffmpeg_mo_parse_keyframes",
        "ffmpeg_mo_keyframes",
        "ffmpeg_mo_compare_timestamps",
    ),
    "metadata": (
        "ffmpeg_mo_meta_type",
        "ffmpeg_mo_meta_set",
        "ffmpeg_mo_meta_chapters",
        "ffmpeg_mo_meta_map",
        "ffmpeg_mo_meta_copy",
        "ffmpeg_mo_meta_dispositions",
        "ffmpeg_mo_meta_programs",
    ),
    "open": (
        "ffmpeg_mo_open",
    ),
    "parameters": (
        "ffmpeg_mo_get_filters",
        "ffmpeg_mo_audio",
        "ffmpeg_mo_subtitle",
        "ffmpeg_mo_bind_filter",
        "ffmpeg_mo_streamcopy",
    ),
    "statistics": (
        "ffmpeg_mo_unescape",
        "ffmpeg_mo_stats_format",
        "ffmpeg_mo_stats_file",
        "ffmpeg_mo_close_stats",
    ),
    "stream": (
        "ffmpeg_mo_add_stream",
        "ffmpeg_mo_encoder_id",
    ),
    "video": (
        "ffmpeg_mo_video",
    ),
})
