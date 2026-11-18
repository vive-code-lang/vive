from prores.dsp.build import LIBRARY, ROOTS
from . import Package, external_archive

package = Package("prores-dsp", "prores/dsp/ffmpeg.patch", "libavcodec/proresdsp", ROOTS,
                  external_archive(LIBRARY.build), ("--enable-decoder=prores,prores_raw",))
