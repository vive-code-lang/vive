from mjpeg.dct_encode.build import OPTIMAL, ROOTS, library
from . import Package


package = Package("mjpeg-dct-encode", "mjpeg/dct_encode/ffmpeg.patch", "libavcodec/mjpegenc",
                  ROOTS, library, ("--enable-encoder=mjpeg,amv", "--enable-decoder=mjpeg,amv",
                                   "--enable-muxer=mjpeg,avi,amv", "--enable-demuxer=mjpeg,avi"),
                  additional_callers=(("libavcodec/mjpegenc_huffman", OPTIMAL),),
                  native_patches=("slice-errors.patch",))
