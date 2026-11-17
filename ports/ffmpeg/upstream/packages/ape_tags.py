from ape.tags.build import ROOTS, library
from . import Package

package = Package(
    feature="ape-tags", patch="ape/tags/ffmpeg.patch", caller="libavformat/apetag", roots=ROOTS,
    library=library, native_options=("--enable-demuxer=ape,wv,tta,aac", "--enable-muxer=wv,tta,adts",
                                     "--enable-encoder=wavpack,tta,aac", "--enable-decoder=ape,wavpack,tta,aac,mjpeg"),
)
