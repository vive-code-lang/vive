"""Build the checked presentation, SDL callback, subtitle, and filter workers."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
WORKERS = {
    "background": ("play_background_draw",),
    "callback": ("play_callback_fill", "play_callback_silence_size", "play_callback_span",
                 "play_callback_copy_bytes", "play_callback_clear_bytes", "play_callback_clock_values"),
    "color_mode": ("play_yuv_mode",),
    "image": ("play_image",),
    "column": ("play_spectrum_column",),
    "filters": ("play_filter_append", "play_filter_release", "play_filter_cycle"),
    "modes": ("play_mode_sync", "play_mode_show"),
    "options": ("play_cli_input", "play_cli_codec", "play_cli_format"),
    "pump": ("play_pump_audio_again", "play_pump_submit", "play_pump_pull", "play_pump_delay"),
    "retire": ("play_subtitle_visible", "play_subtitle_expired",
               "play_subtitle_clip", "play_subtitle_clear"),
    "screen": ("play_screen_open", "play_screen_display"),
    "scheduler": ("play_video_refresh",),
    "visualizer": ("play_visualizer", "play_visualizer_store", "play_visualizer_window", "play_visualizer_nyquist"),
}


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    floating = runtime.parent / "std"
    permissions = {"column": (floating / "ambient_f64.vive",),
                   "callback": (floating / "ambient_f64.vive",),
                   "image": (HERE / "bitmap.vive", HERE / "color_mode.vive", HERE / "retire.vive",
                             floating / "ambient_f32.vive", floating / "ambient_f64.vive"),
                   "pump": (floating / "ambient_f64.vive",),
                   "retire": (floating / "ambient_f32.vive", floating / "ambient_f64.vive"),
                   "scheduler": (HERE / "picture.vive", HERE / "retire.vive", HERE / "visual.vive",
                                 floating / "ambient_f32.vive", floating / "ambient_f64.vive"),
                   "visualizer": (HERE / "column.vive", floating / "ambient_f32.vive",
                                  floating / "ambient_f64.vive")}
    groups = []
    for stem, names in WORKERS.items():
        source = HERE / (stem + ".vive")
        groups.append((source, names, (source, *permissions.get(stem, ()))))
    header = "vive_ffplay_playback.h"
    (link / header).write_bytes((HERE / header).read_bytes())
    # The upstream RDFT window is compiled with FFmpeg's normal math flags.
    # Its literal 1.0 can contract into the multiply before rounding.
    window_flags = ("-fno-rounding-math", "-ffp-contract=on", "-fno-math-errno", "-fno-signed-zeros")
    return archive_exports(link, compiler, runtime, cc, header, "libvive_ffplay_playback.a",
                           groups, ("-fno-fast-math", "-frounding-math", "-ffp-contract=off"),
                           root_flags={"play_visualizer_window": window_flags})
