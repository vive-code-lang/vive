from avutil.option_values.build import ROOTS, library
from . import Package


package = Package("opt-values", "avutil/option_values/ffmpeg.patch", "libavutil/opt", ROOTS, library)
