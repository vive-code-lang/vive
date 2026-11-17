from avutil.option_ranges.build import ROOTS, library
from . import Package


package = Package("opt-ranges", "avutil/option_ranges/ffmpeg.patch", "libavutil/opt", ROOTS,
                  library, ())
