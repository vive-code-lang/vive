"""Build the native RealText and SubViewer demuxers with checked headers, probing and clocks."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {'timestamp.vive': ('realtext_clock', 'realtext_detect', 'subviewer_event_clock', 'subviewer_detect'),
         'realtext.vive': ('realtext_chunk', 'realtext_header'),
         'subviewer.vive': ('subviewer_line', 'subviewer_metadata', 'subviewer_header')}
FLAGS = ['--enable-demuxer=realtext,subviewer,matroska', '--enable-decoder=realtext,subviewer',
         '--enable-encoder=ass', '--enable-muxer=ass,matroska']


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, 'subtitle_clock.h', 'VIVE_SUBTITLE_CLOCK_LOCAL',
                                extra_headers=(HERE.parent / 'subtitles/subtitle_scan_status.h', HERE / 'realtext_input.h', HERE / 'subviewer_input.h'))


if __name__ == '__main__':
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, version3=False)
