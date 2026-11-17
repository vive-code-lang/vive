"""Read and deliver both forms of the Apple MJPEG-B packet."""
from mjpeg.mjpegb.build import ROOTS, library
from . import Package

package = Package("mjpegb", "mjpeg/mjpegb/ffmpeg.patch", "libavcodec/mjpegbdec", ROOTS, library,
                  ("--enable-decoder=mjpegb,media100", "--enable-demuxer=mov",
                   "--enable-bsf=media100_to_mjpegb"))
