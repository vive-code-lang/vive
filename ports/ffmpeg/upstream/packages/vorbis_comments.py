from ogg.comments.build import READ, WRITE, library
from . import Package


package = Package(
    feature="vorbis-comments", patch="ogg/comments/registered.patch",
    caller="libavformat/oggparsevorbis", roots=READ, library=library,
    native_options=("--enable-demuxer=ogg,flac", "--enable-muxer=ogg,flac"),
    additional_callers=(("libavformat/vorbiscomment", WRITE),),
    native_patches=("ffmpeg.patch",),
)
