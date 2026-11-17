from avfilter.hilbert_source.build import DRIVER, FILTERS, HILBERT, library
from . import Package

package = Package(
    feature="hilbert-source", patch="avfilter/hilbert_source/ffmpeg.patch",
    caller="libavfilter/asrc_hilbert", roots=DRIVER + HILBERT,
    library=library, native_options=(FILTERS,),
)
