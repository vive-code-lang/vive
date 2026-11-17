from avformat.game_audio.build import PACKETS, library, roots
from . import Package

package = Package(
    feature="game-audio",
    patch="avformat/game_audio/ffmpeg.patch",
    caller="libavformat/genh",
    roots=roots("genh"),
    additional_callers=tuple(("libavformat/" + name, roots(name)) for name in ("msf", "musx", "rsd")),
    library=library,
    native_options=("--enable-demuxer=" + ",".join((*PACKETS, "wav")),
                    "--enable-decoder=adpcm_psx,adpcm_ima_dat4,atrac3,mp3float,pcm_s16be,pcm_s16le,"
                    "pcm_s16be_planar,pcm_s16le_planar,pcm_s8_planar,pcm_s8,pcm_u8,adpcm_dtk,"
                    "adpcm_ima_wav,sdx2_dpcm,adpcm_ima_ws,adpcm_aica,adpcm_thp,adpcm_ima_qt,"
                    "adpcm_thp_le,adpcm_ima_rad,xma2",
                    "--enable-parser=mpegaudio", "--enable-encoder=pcm_s16le,rawvideo",
                    "--enable-muxer=pcm_s16le,crc"),
)
