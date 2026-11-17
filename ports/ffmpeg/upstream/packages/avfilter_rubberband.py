from avfilter.audio_plugins.rubberband.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="rubberband-host", patch="avfilter/audio_plugins/rubberband/ffmpeg.patch",
                  caller="libavfilter/af_rubberband", roots=roots(ROOTS), library=library,
                  native_options=(FILTER,), caller_conditions=(("libavfilter/af_rubberband", "CONFIG_RUBBERBAND_FILTER"),))
