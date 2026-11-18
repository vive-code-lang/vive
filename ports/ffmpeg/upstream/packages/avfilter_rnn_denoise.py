from avfilter.rnn_denoise.build import ROOTS, library
from . import Package, roots

package = Package("rnn-denoise", "avfilter/rnn_denoise/ffmpeg.patch",
                  "libavfilter/af_arnndn", roots(ROOTS), library, ("--enable-filter=arnndn",))
