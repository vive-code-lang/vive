"""Shared frame, model and prediction paths in the four registered VP5/VP6 decoders."""
from vp56.build import ROOTS, library
from . import Package, external_archive

package = Package(
    feature="vp56", patch="vp56/ffmpeg.patch", caller="libavcodec/vp56",
    roots=ROOTS, library=external_archive(library),
    native_options=("--enable-decoder=vp5,vp6,vp6a,vp6f", "--enable-demuxer=avi,ea,flv,mov"),
)
