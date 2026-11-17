from matroska.additions_mux.build import PACKET, TRACK, library
from . import Package

CALLER = "libavformat/matroskaenc"
package = Package(feature="mkv-additions-mux", patch="matroska/additions_mux/ffmpeg.patch",
                  caller=CALLER, roots=PACKET, library=library,
                  native_options=("--enable-muxer=matroska",),
                  configured_roots=(("CONFIG_MATROSKA_MUXER", TRACK),),
                  caller_conditions=((CALLER, "CONFIG_MATROSKA_MUXER"), (CALLER, "CONFIG_WEBM_MUXER")))
