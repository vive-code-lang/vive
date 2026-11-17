from ape.decoder.build import CALLS, library
from . import Package


package = Package(
    feature="ape-decode", patch="ape/decoder/registered.patch", caller="libavcodec/apedec",
    roots=CALLS, library=library,
    native_options=("--enable-decoder=ape,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le", "--enable-demuxer=ape",
                    "--enable-muxer=pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le,framecrc,framemd5,wav",
                    "--enable-encoder=pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le",
                    "--enable-filter=atrim,aresample"),
)
