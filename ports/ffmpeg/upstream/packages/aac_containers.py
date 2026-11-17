from aac.containers.demux.build import ADTS, LOAS, library
from . import Package

package = Package("aac-containers", "aac/containers/demux/ffmpeg.patch", "libavformat/aacdec",
                  ADTS, library, ("--enable-demuxer=aac,loas", "--enable-parser=aac,aac_latm"),
                  additional_callers=(("libavformat/loasdec", LOAS),))
