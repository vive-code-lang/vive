from avformat.cvg.build import INPUT, OUTPUT, library
from . import Package

package = Package(
    feature="cvg",
    patch="avformat/cvg/ffmpeg.patch",
    caller="libavformat/argo_cvg",
    roots=(*INPUT, *OUTPUT),
    library=library,
    native_options=("--enable-demuxer=argo_cvg,vag", "--enable-muxer=argo_cvg,pcm_s16le",
                    "--enable-decoder=adpcm_psx", "--enable-encoder=pcm_s16le"),
)
