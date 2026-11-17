from aac.containers.adts_mux.build import ROOTS, library
from . import Package

package = Package("aac-adts-mux", "aac/containers/adts_mux/ffmpeg.patch", "libavformat/adtsenc",
                  ROOTS, library, ("--enable-muxer=adts",), native_patches=("native-wire-fields.patch",))
