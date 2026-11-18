from avfilter.affine_projection.build import FILTERS, FRAMES, SAMPLES, library
from . import Package

package = Package(
    feature="affine-projection", patch="avfilter/affine_projection/ffmpeg.patch", caller="libavfilter/af_aap",
    roots=FRAMES + SAMPLES, library=library, native_options=(FILTERS,),
)
