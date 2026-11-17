from avfilter.amplitude.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="amplitude", patch="avfilter/amplitude/ffmpeg.patch", library=library,
    caller="libavfilter/af_dcshift", roots=ROOTS["dcshift.vive"], native_options=(FILTERS,),
    additional_callers=(("libavfilter/af_deesser", ROOTS["../deesser/deesser.vive"]),
                        ("libavfilter/af_acontrast", ROOTS["contrast.vive"]),
                        ("libavfilter/af_acrusher", ROOTS["crusher.vive"]),
                        ("libavfilter/audio", ROOTS["frame.vive"])),
    caller_conditions=(("libavfilter/af_deesser", "CONFIG_DEESSER_FILTER"),
                       ("libavfilter/af_acontrast", "CONFIG_ACONTRAST_FILTER"),
                       ("libavfilter/af_acrusher", "CONFIG_ACRUSHER_FILTER"),
                       ("libavfilter/af_dcshift", "CONFIG_DCSHIFT_FILTER")),
)
