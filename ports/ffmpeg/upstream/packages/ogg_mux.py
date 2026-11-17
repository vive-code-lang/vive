from ogg.mux.build import HEADERS, PACKETS, PAGES, STREAMS, XIPH, library
from . import Package


package = Package(
    "ogg-mux", "ogg/mux/ffmpeg.patch", "libavformat/oggenc", (*HEADERS, *PAGES, *STREAMS, *PACKETS), library,
    ("--enable-muxer=ogg,oga,ogv,spx,opus", "--enable-demuxer=ogg,flac",
     "--enable-encoder=flac,opus,vorbis", "--enable-decoder=flac,opus,speex,theora,vorbis,vp8",
     "--enable-parser=flac,opus,vp8"),
    additional_callers=(("libavcodec/xiph", XIPH),),
)
