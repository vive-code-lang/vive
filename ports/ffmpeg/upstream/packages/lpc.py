from lpc.build import library
from . import Package

package = Package("lpc", "lpc/ffmpeg.patch", "libavcodec/lpc", ("ff_lpc_callback_window", "ff_lpc_callback_correlate",
                   "ff_lpc_fit", "ff_lpc_ref_f32", "ff_lpc_ref_i32"), library,
                  ("--enable-encoder=flac,alac,mlp,truehd,ra_144,aac,comfortnoise",
                   "--enable-decoder=pcm_s16le,flac,alac,mlp,truehd,ra_144,aac,comfortnoise",
                   "--enable-filter=aresample,aformat,anull",
                   "--enable-muxer=flac,mov,mlp,truehd,rm,framecrc,adts,data",
                   "--enable-demuxer=flac,mov,mlp,truehd,rm,pcm_s16le"))
