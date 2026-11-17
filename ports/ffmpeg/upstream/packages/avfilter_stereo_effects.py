from avfilter.stereo_effects.build import FILTERS, library
from . import Package

package = Package(
    feature="stereo-effects", patch="avfilter/stereo_effects/ffmpeg.patch",
    caller="libavfilter/af_extrastereo", roots=("stereo_frame", "extrastereo"),
    additional_callers=(("libavfilter/af_stereowiden",
                         ("stereo_frame", "stereo_delay_size", "stereowiden")),
                        ("libavfilter/af_haas", ("stereo_frame", "haas_capacity", "haas_delay",
                                                "haas_balance", "stereo_haas"))),
    library=library, native_options=(FILTERS,),
)
