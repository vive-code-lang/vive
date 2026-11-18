"""VP5 bitstream syntax, adaptive coefficients, motion-vector deltas and edge filtering."""
from vp5.build import DECODER, EDGE, library
from . import Package, external_archive

package = Package(
    feature="vp5", patch="vp5/ffmpeg.patch", caller="libavcodec/vp5",
    roots=DECODER, library=external_archive(library),
    native_options=("--enable-decoder=vp5", "--enable-demuxer=avi"),
    additional_callers=(("libavcodec/vp5dsp", EDGE),),
)
