from svq3_stream.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("svq3-stream", "svq3_stream/ffmpeg.patch", "libavcodec/svq3",
                  roots(ROOTS), external_archive(library), (*FLAGS, "--enable-zlib"))
