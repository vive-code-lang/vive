from avutil.option_render.build import ROOTS, library
from . import Package


package = Package("opt-render", "avutil/option_render/ffmpeg.patch", "libavutil/opt", ROOTS, library)
