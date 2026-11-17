from fftools.command_package import command_package


package = command_package("option_context", "ffmpeg_opt", {
    "devices": (
        "ffmpeg_oc_show_hardware",
        "ffmpeg_oc_init_device",
        "ffmpeg_oc_filter_device",
    ),
    "help": (
        "ffmpeg_oc_help",
    ),
    "lifetime": (
        "ffmpeg_oc_uninit",
    ),
    "system": (
        "ffmpeg_oc_timelimit",
    ),
})
