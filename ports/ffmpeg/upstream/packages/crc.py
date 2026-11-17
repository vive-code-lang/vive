from avutil.crc.build import ROOTS, library
from . import Package

package = Package("crc", "avutil/crc/ffmpeg.patch", "libavutil/crc", ROOTS, library,
                  configured_roots=(("!CONFIG_HARDCODED_TABLES", "crc_init_builtin"),))
