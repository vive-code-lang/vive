from avfilter.compensationdelay.build import FILTER, ROOTS, library
from . import Package

package = Package(
    feature="compensationdelay",
    patch="avfilter/compensationdelay/ffmpeg.patch",
    caller="libavfilter/af_compensationdelay",
    roots=tuple(name for names in ROOTS.values() for name in names),
    library=library,
    native_options=(FILTER,),
)
