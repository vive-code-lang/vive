from avfilter.audio_measurements.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="audio-measurements",
    patch="avfilter/audio_measurements/ffmpeg.patch",
    caller="libavfilter/af_volumedetect",
    roots=ROOTS["volume"],
    additional_callers=(("libavfilter/af_silencedetect", ROOTS["silence"]),),
    library=library,
    native_options=(FILTERS,),
)
