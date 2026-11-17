from avutil.option_defaults.build import ROOTS, library
from . import Package


package = Package("opt-defaults", "avutil/option_defaults/ffmpeg.patch", "libavutil/opt", ROOTS,
                  library, ())
