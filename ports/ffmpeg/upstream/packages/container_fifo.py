"""AVContainerFifo pooled callbacks, ownership and AVFrame transfers."""
from avutil.container_fifo.build import ROOTS, library
from . import Package

package = Package("container-fifo", "avutil/container_fifo/ffmpeg.patch", "libavutil/container_fifo", ROOTS, library)
