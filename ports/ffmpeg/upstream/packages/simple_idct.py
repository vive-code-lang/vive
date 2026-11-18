from simple_idct.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("simple-idct", "simple_idct/ffmpeg.patch", "libavcodec/simple_idct", roots(ROOTS),
                  external_archive(library), FLAGS,
                  caller_conditions=(("libavcodec/simple_idct", "CONFIG_IDCTDSP"),))
