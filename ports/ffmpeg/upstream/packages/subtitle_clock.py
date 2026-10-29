from subtitle_clock.build import FLAGS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(
    feature='subtitle-clock', patch='subtitle_clock/ffmpeg.patch', caller='libavformat/realtextdec',
    roots=('realtext_clock', 'realtext_detect', 'realtext_chunk', 'realtext_header'),
    additional_callers=(('libavformat/subviewerdec', ('subviewer_line', 'subviewer_metadata', 'subviewer_header', 'subviewer_detect')),),
    library=library, native_options=tuple(FLAGS),
)
