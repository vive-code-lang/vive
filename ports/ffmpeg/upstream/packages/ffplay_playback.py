from play.registered.build import WORKERS, library
from . import Package, roots


# The subtitle predicate is also callable by the public numerical comparison.
# The complete audio worker can call the shared retry predicate directly.
private_roots = {"play_subtitle_visible", "play_pump_audio_again"}

package = Package(
    feature="ffplay-playback",
    patch="play/registered/ffmpeg.patch",
    caller="fftools/ffplay",
    roots=tuple(root for root in roots(WORKERS) if root not in private_roots),
    configured_roots=(("!CONFIG_LIBVIVE_FFPLAY_AUDIO", "play_pump_audio_again"),),
    library=library,
    native_options=("--enable-decoder=pgssub", "--enable-demuxer=sup",
                    "--enable-filter=showinfo,ashowinfo,setsar", "--enable-bsf=pgs_frame_merge"),
)
