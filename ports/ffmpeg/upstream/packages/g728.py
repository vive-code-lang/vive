"""G.728 low-delay CELP speech decoder."""
from g728.build import CONTROL, FLAGS, FORMAT, PACKET, TABLES, library
from . import Package

package = Package("g728", "g728/ffmpeg.patch", "libavcodec/g728dec",
                  (*CONTROL, *PACKET, *TABLES), library, FLAGS, additional_callers=(("libavformat/g728dec", FORMAT),),
                  configure_patches=("celp/schedule.patch",))
