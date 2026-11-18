"""Frame and slice decoding for the registered classic ProRes decoder."""
from prores.decoder.build import ROOTS, library
from . import Package


package = Package("prores-decoder", "prores/decoder/ffmpeg.patch", "libavcodec/proresdec",
                  ROOTS, library, ("--enable-decoder=prores",))
