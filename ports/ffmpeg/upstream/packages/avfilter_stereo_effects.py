from avfilter.stereo_effects.build import FILTERS, library
from . import Package

package = Package(
    feature="stereo-effects", patch="avfilter/stereo_effects/ffmpeg.patch",
    caller="libavfilter/vive_stereo_effects", roots=("stereo_frame",),
    additional_callers=(("libavfilter/af_extrastereo", ("extrastereo",)),
                        ("libavfilter/af_stereowiden",
                         ("stereo_delay_size", "stereowiden")),
                        ("libavfilter/af_haas", ("haas_capacity", "haas_delay",
                                                "haas_balance", "stereo_haas"))),
    library=library, native_options=(FILTERS,),
)
