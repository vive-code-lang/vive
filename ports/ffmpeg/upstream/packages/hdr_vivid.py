from h26x.hdr_vivid.build import FLAGS, ROOTS, library
from . import Package

package = Package("hdr-vivid", "h26x/hdr_vivid/ffmpeg.patch", "libavcodec/dynamic_hdr_vivid",
                  ROOTS, library, FLAGS)
