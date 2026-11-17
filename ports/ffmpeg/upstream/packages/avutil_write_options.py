from avutil.option_access.build import ROOTS, library
from . import Package


package = Package("opt-access", "avutil/option_access/ffmpeg.patch", "libavutil/opt", ROOTS,
                  library, ())
