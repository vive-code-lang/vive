from h26x.vvc_interpolation.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("vvc-interpolation", "h26x/vvc_interpolation/ffmpeg.patch", "libavcodec/vvc/dsp",
                  roots(ROOTS), external_archive(library), FLAGS)
