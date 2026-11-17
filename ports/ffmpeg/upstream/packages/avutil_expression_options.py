from avutil.option_expression.build import ROOTS, library
from . import Package


package = Package("opt-expression", "avutil/option_expression/ffmpeg.patch",
                  "libavutil/opt", ROOTS, library)
