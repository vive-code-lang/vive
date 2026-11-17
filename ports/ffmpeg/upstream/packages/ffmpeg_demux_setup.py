from fftools.command_package import command_package


package = command_package("demux_setup", "ffmpeg_demux", {
    "attachments": (
        "ffmpeg_ds_reserved_name",
        "ffmpeg_ds_safe_name",
        "ffmpeg_ds_dump_attachment",
    ),
    "codec": (
        "ffmpeg_ds_choose_decoder",
        "ffmpeg_ds_guess_layout",
        "ffmpeg_ds_unused",
        "ffmpeg_ds_display_matrix",
    ),
    "descriptor": (
        "ffmpeg_ds_add_stream",
        "ffmpeg_ds_allocate_stream",
        "ffmpeg_ds_allocate_file",
    ),
    "groups": (
        "ffmpeg_ds_tile_grid",
        "ffmpeg_ds_add_group",
        "ffmpeg_ds_allocate_group",
    ),
    "lifetime": (
        "ffmpeg_ds_free_stream",
        "ffmpeg_ds_free_group",
        "ffmpeg_ds_close",
        "ffmpeg_ds_final_stats",
    ),
})
