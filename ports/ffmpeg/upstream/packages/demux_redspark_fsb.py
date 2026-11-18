from avformat.game_banks.build import library, roots
from . import Package

package = Package(
    feature="game-banks",
    patch="avformat/game_banks/ffmpeg.patch",
    caller="libavformat/fsb",
    roots=roots("fsb"),
    additional_callers=(("libavformat/redspark", roots("redspark")),),
    library=library,
    native_options=("--enable-demuxer=fsb,redspark,wav", "--enable-decoder=pcm_s16le,adpcm_ima_wav,"
                    "adpcm_psx,adpcm_thp,xma2", "--enable-encoder=pcm_s16le,rawvideo",
                    "--enable-muxer=pcm_s16le,crc"),
)
