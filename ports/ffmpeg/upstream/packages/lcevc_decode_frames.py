from h26x.lcevc_decode_frames.build import ROOTS, library
from . import Package

package = Package(feature="lcevc-decode-frames", patch="h26x/lcevc_decode_frames/ffmpeg.patch",
                  caller="libavcodec/decode", roots=(), library=library,
                  configured_roots=tuple(("CONFIG_LIBLCEVC_DEC", root) for root in ROOTS))
