"""Registered predictive lossless JPEG encoding with reversible RGB and planar MCUs."""
from mjpeg.lossless_encode.build import ROOTS, library
from . import Package


package = Package(
    feature="ljpeg-encode", patch="mjpeg/lossless_encode/ffmpeg.patch",
    caller="libavcodec/ljpegenc", roots=ROOTS, library=library,
    native_options=("--enable-encoder=ljpeg", "--enable-decoder=mjpeg",
                    "--enable-muxer=avi", "--enable-demuxer=avi"),
)
