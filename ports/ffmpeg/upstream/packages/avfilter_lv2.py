from avfilter.audio_plugins.lv2.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="lv2-host", patch="avfilter/audio_plugins/lv2/ffmpeg.patch",
                  caller="libavfilter/af_lv2", roots=roots(ROOTS), library=library,
                  native_options=(FILTER,), caller_conditions=(("libavfilter/af_lv2", "CONFIG_LV2_FILTER"),))
