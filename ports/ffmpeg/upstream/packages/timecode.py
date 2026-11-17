from avutil.timecode.build import INTERNAL, PUBLIC, library
from . import Package


package = Package("timecode", "avutil/timecode/ffmpeg.patch", "libavutil/timecode",
                  PUBLIC, library, (), additional_callers=(("libavutil/timecode_internal", INTERNAL),))
