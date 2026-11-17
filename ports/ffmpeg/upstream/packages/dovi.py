from h26x.dovi.build import CONTEXT, DECODER, library
from . import Package

package = Package("dovi", "h26x/dovi/ffmpeg.patch", "libavcodec/dovi_rpudec", DECODER, library,
                  ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc,mov",
                   "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5"),
                  additional_callers=(("libavcodec/dovi_rpu", CONTEXT),))
