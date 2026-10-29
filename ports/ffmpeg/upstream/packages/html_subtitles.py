from html_subtitles.build import library
from . import Package

package = Package(
    feature='html-subtitles',
    patch='html_subtitles/ffmpeg.patch',
    caller='libavcodec/htmlsubtitles',
    roots=('html_convert',),
    library=library,
    native_options=('--enable-decoder=srt,subrip,sami', '--enable-demuxer=srt,sami'),
)
