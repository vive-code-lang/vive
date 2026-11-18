"""FFmpeg's JPEG-LS encoder, from input frame geometry through packet serialization."""
from mjpeg.jpegls_encode.build import ROOTS, library
from . import Package


package = Package(
    feature="jpegls-encode", patch="mjpeg/jpegls_encode/ffmpeg.patch",
    caller="libavcodec/jpeglsenc", roots=ROOTS, library=library,
    native_options=("--enable-encoder=jpegls", "--enable-muxer=avi", "--enable-demuxer=avi"),
)
