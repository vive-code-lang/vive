"""Checked clocks, frame scheduling and demuxer control in the SDL player."""
from play.clock import build as clock
from play.read_pause import build as pause
from play.read_startup import build as startup
from play.refresh import build as refresh
from . import Package


def player(feature, module, procedures, *, native_options=(), native_patches=(), **options):
    def archive(link, compiler, cc, runtime):
        return module.library(link, compiler, runtime, cc, **options)

    return Package("ffplay-" + feature, f"play/{module.HERE.name}/ffmpeg.patch",
                   "fftools/ffplay", procedures, archive, native_options, native_patches=native_patches)


packages = (
    player("clock", clock, clock.PROCS, native_options=("--enable-protocol=fd",),
           native_patches=("state.patch",)),
    player("refresh", refresh, refresh.PROCS),
    player("read-startup", startup, ("play_read_presentation", "play_start_match", "play_start_target",
                                     "play_start_buffer"),
           native_patches=("initial_seek.patch",), local_exports=False),
    player("read-pause", pause, ("play_read_pause", "play_pause_match"), local_exports=False),
)
