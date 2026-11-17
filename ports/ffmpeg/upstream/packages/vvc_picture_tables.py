from h26x.vvc_picture_tables.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-picture-tables", "h26x/vvc_picture_tables/ffmpeg.patch", "libavcodec/vvc/dec",
                  ROOTS, library, FLAGS, native_patches=("native-table-ownership.patch",))
