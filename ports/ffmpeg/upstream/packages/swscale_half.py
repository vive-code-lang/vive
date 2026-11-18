from swscale.half_tables.build import library
from . import Package

package = Package(feature="sws-half", patch="swscale/half_tables/ffmpeg.patch",
                  caller="libavutil/half2float", roots=(), library=library,
                  caller_features=(("libavutil/half2float", "!HAVE_FAST_FLOAT16", ("ffhalf_widen_tables",)),
                                   ("libavutil/float2half", "!HAVE_FAST_FLOAT16", ("ffhalf_narrow_tables",))),
                  caller_conditions=(("libavutil/half2float", "CONFIG_STATIC"),
                                     ("libavutil/float2half", "CONFIG_STATIC")),
                  native_options=("--enable-decoder=phm", "--enable-encoder=phm",))
