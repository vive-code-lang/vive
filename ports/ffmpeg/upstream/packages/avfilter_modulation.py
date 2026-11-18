from avfilter.modulation.build import FILTERS, ROOTS, library
from . import Package, roots

package = Package(
    feature="modulation", patch="avfilter/modulation/ffmpeg.patch",
    caller="libavfilter/vive_modulation", roots=tuple(root for root in roots(ROOTS) if root != "modulation_table"),
    additional_callers=(("libavfilter/generate_wave_table", ("modulation_table",)),),
    library=library, native_options=(FILTERS,),
)
