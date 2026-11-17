from avfilter.pocketsphinx.build import FILTER, REGISTERED_ROOTS, library
from . import Package

CALLER = "libavfilter/af_asr"
package = Package(feature="pocketsphinx-asr", patch="avfilter/pocketsphinx/ffmpeg.patch",
                  caller=CALLER, roots=REGISTERED_ROOTS, library=library, native_options=(FILTER,),
                  caller_conditions=((CALLER, "CONFIG_ASR_FILTER"),))
