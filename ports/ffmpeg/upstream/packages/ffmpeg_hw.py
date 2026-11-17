from fftools.command_package import command_package


package = command_package("hardware", "ffmpeg_hw", {
    "devices": (
        "ffmpeg_hw_by_type",
        "ffmpeg_hw_by_name",
        "ffmpeg_hw_add",
        "ffmpeg_hw_default_name",
        "ffmpeg_hw_for_filter",
        "ffmpeg_hw_free_all",
    ),
    "parse": (
        "ffmpeg_hw_parse",
        "ffmpeg_hw_from_type",
    ),
})
