from avutil.option_listing.build import ROOTS, library
from . import Package


package = Package("opt-listing", "avutil/option_listing/ffmpeg.patch", "libavutil/opt", ROOTS, library)
