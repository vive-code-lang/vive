"""G.728 low-delay CELP speech decoder."""
from g728.build import CONTROL, FLAGS, FORMAT, PACKET, TABLES, library
from celp.build import SCHEDULE_PRODUCTS
from . import Package

package = Package("g728", "g728/ffmpeg.patch", "libavcodec/g728dec",
                  (*CONTROL, *PACKET, *TABLES), library, FLAGS, additional_callers=(("libavformat/g728dec", FORMAT),),
                  shared_products=SCHEDULE_PRODUCTS, configure_patches=("celp/schedule.patch",))
