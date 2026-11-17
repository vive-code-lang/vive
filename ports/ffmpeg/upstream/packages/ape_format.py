from ape.format.build import ROOTS, library
from . import Package

package = Package(
    feature="ape-format", patch="ape/format/ffmpeg.patch", caller="libavformat/ape", roots=ROOTS,
    library=library, native_options=("--enable-demuxer=ape", "--enable-decoder=ape",
                                     "--enable-filter=atrim,aresample", "--enable-muxer=crc,pcm_s32le"),
)
