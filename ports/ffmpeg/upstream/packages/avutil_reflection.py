from avutil.option_lookup.build import ROOTS, library
from . import Package


package = Package("opt-lookup", "avutil/option_lookup/ffmpeg.patch", "libavutil/opt", ROOTS,
                  library, ())
