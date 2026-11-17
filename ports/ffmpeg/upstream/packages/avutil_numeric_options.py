from avutil.option_number.build import ROOTS, library
from . import Package


package = Package("opt-number", "avutil/option_number/ffmpeg.patch", "libavutil/opt", ROOTS,
                  library, ())
