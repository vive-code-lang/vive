from avfilter.delay_modulation.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="delay-modulation",
    patch="avfilter/delay_modulation/ffmpeg.patch",
    caller="libavfilter/vive_delay_modulation",
    roots=ROOTS["frame.vive"],
    additional_callers=(("libavfilter/af_aphaser", ROOTS["phaser.vive"]),
                        ("libavfilter/af_flanger", ROOTS["flanger.vive"]),
                        ("libavfilter/af_chorus", ROOTS["chorus.vive"])),
    library=library,
    native_options=(FILTERS,),
)
