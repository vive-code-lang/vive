from aac.containers.latm_mux.build import ROOTS, library
from . import Package

package = Package("latm-mux", "aac/containers/latm_mux/ffmpeg.patch", "libavformat/latmenc",
                  ROOTS, library, ("--enable-muxer=latm",), native_patches=("native-config.patch", "native-als-config.patch"))
