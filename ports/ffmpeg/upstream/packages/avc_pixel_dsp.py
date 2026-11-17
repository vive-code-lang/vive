from h26x.avc_pixel_dsp.build import FLAGS, ROOTS, WORD_ROOTS, library
from . import Package

package = Package(feature="avc-pixel-dsp", patch="h26x/avc_pixel_dsp/ffmpeg.patch",
                  caller="libavcodec/h264dsp", roots=ROOTS, library=library,
                  native_options=FLAGS, configured_roots=WORD_ROOTS)
