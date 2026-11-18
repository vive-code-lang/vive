from play.registered.build import WORKERS, library
from . import Package, roots


# The subtitle predicate has a public numerical probe. The complete audio
# and event workers also invoke their shared policies inside Surface.
private_roots = {"play_subtitle_visible", "play_pump_audio_again", "play_filter_cycle"}

package = Package(
    feature="ffplay-playback",
    patch="play/registered/ffmpeg.patch",
    caller="fftools/ffplay",
    roots=tuple(root for root in roots(WORKERS) if root not in private_roots),
    configured_roots=(("!CONFIG_LIBVIVE_FFPLAY_AUDIO", "play_pump_audio_again"),
                      ("!CONFIG_LIBVIVE_FFPLAY_EVENTS", "play_filter_cycle")),
    library=library,
    native_options=("--enable-decoder=pgssub", "--enable-demuxer=sup",
                    "--enable-filter=showinfo,ashowinfo,setsar", "--enable-bsf=pgs_frame_merge"),
)
