"""Raw Annex B and low-overhead AV1 input formats."""
from av1.demux.build import COMMON, PACKETS, library
from . import Package

package = Package("av1-demux", "av1/demux/ffmpeg.patch", "libavformat/av1dec", COMMON, library,
                  ("--enable-demuxer=av1,obu",),
                  configured_roots=(("CONFIG_AV1_DEMUXER", PACKETS[0]), ("CONFIG_OBU_DEMUXER", PACKETS[1])))
