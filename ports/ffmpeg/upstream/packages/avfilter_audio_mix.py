from avfilter.audio_mix.build import FILTERS, MIX, MULTIPLY, library
from . import Package

package = Package(
    feature="audio-mix", patch="avfilter/audio_mix/ffmpeg.patch",
    caller="libavfilter/af_amultiply",
    roots=tuple(root for roots in MULTIPLY.values() for root in roots),
    additional_callers=(("libavfilter/af_amix", tuple(root for roots in MIX.values() for root in roots)),),
    library=library, native_options=(FILTERS,),
)
