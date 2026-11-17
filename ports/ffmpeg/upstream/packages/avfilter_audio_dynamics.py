from avfilter.audio_dynamics.build import FILTERS, ROOTS, library
from . import Package, roots

package = Package(
    feature="audio-dynamics", patch="avfilter/audio_dynamics/ffmpeg.patch",
    caller="libavfilter/vive_audio_dynamics", roots=roots(ROOTS),
    library=library, native_options=(FILTERS,),
)
