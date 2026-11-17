from avfilter.audio_plugins.ladspa.build import FILTER, ROOTS, library
from . import Package, roots

CALLER = "libavfilter/af_ladspa"
package = Package(feature="ladspa", patch="avfilter/audio_plugins/ladspa/ffmpeg.patch",
                  caller=CALLER, roots=roots(ROOTS), library=library, native_options=(FILTER,),
                  caller_conditions=((CALLER, "CONFIG_LADSPA_FILTER"),))
