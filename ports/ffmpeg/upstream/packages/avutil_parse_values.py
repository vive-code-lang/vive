from avutil.option_parse_values.build import ROOTS, library
from . import Package


package = Package("opt-parse-values", "avutil/option_parse_values/ffmpeg.patch",
                  "libavutil/opt", ROOTS, library)
