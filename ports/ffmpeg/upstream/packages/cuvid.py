from cuvid.build import CODECS, ROOTS, library
from . import Package

CALLER = "libavcodec/cuviddec"
package = Package("cuvid", "cuvid/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-decoder=" + ",".join(codec + "_cuvid" for codec in CODECS),),
                  caller_conditions=((CALLER, "CONFIG_CUVID"),),
                  native_pkgconfig=(("--enable-ffnvcodec", "ffnvcodec"), ("--enable-cuvid", "ffnvcodec")))
