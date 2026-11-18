"""RealAudio 2.0 (28.8K) decoder."""
from realaudio.ra288.build import CONTROL, FLAGS, PACKET, library
from celp.build import SCHEDULE_PRODUCTS
from . import Package

package = Package("ra288", "realaudio/ra288/ffmpeg.patch", "libavcodec/ra288",
                  (*CONTROL, *PACKET), library, FLAGS, shared_products=SCHEDULE_PRODUCTS, configure_patches=("celp/schedule.patch",))
