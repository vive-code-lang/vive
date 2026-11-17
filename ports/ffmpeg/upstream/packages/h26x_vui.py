from h26x.vui.build import FLAGS, ROOTS, library
from . import Package


package = Package("vui", "h26x/vui/ffmpeg.patch", "libavcodec/h2645_vui", ROOTS, library, FLAGS)
