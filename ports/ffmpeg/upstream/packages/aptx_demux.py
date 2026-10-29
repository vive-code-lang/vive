from aptx.build import library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, compiler, cc, runtime, local_exports=False)


package = Package(
    feature="aptx-demux",
    patch="aptx/ffmpeg.patch",
    caller="libavformat/aptxdec",
    roots=("aptx_read_header", "aptx_read_packet"),
    library=library,
    native_options=(
        "--enable-demuxer=aptx,aptx_hd,wav",
        "--enable-muxer=aptx,aptx_hd,framecrc,pcm_s32le",
        "--enable-decoder=aptx,aptx_hd,pcm_s16le",
        "--enable-encoder=aptx,aptx_hd,pcm_s16le,pcm_s32le,rawvideo",
        "--enable-filter=aresample",
    ),
)
