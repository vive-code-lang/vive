from avfilter.audio_quality.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="audio-quality", patch="avfilter/audio_quality/ffmpeg.patch",
    caller="libavfilter/af_asdr",
    roots=tuple(root for roots in ROOTS.values() for root in roots),
    library=library, native_options=(FILTERS,),
)
