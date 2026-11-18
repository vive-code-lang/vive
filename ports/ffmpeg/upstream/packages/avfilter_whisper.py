from avfilter.whisper.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature='whisper-host', patch='avfilter/whisper/ffmpeg.patch',
                  caller='libavfilter/af_whisper', roots=roots(ROOTS), library=library,
                  native_options=(FILTER,), caller_conditions=(('libavfilter/af_whisper', 'CONFIG_WHISPER_FILTER'),))
