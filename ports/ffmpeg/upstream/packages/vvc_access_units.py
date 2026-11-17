from h26x.vvc_access_units.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-access-units", "h26x/vvc_access_units/ffmpeg.patch", "libavcodec/vvc/dec",
                  ROOTS, library, FLAGS, native_patches=("native-missing-slice.patch",))
