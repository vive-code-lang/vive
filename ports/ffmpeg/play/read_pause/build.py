"""Build the registered FFplay reader pause and resume decisions."""
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from play.refresh.build import arguments, build


def library(link, native, runtime, cc, source=None, flags=(), *, local_exports=True):
    source = (source or HERE / 'pause.vive').resolve()
    header, adapter = 'vive_ffplay_read_pause.h', 'ffplay_read_pause_vive.h'
    link.mkdir(parents=True, exist_ok=True)
    for filename in (header, adapter):
        shutil.copyfile(HERE / filename, link / filename)
    match = (source, ('play_pause_match',), ())
    reader = (source, ('play_read_pause',), (source,))
    if local_exports:
        embed_exports(link / adapter, native, runtime, 'VIVE_FFPLAY_READ_PAUSE_ROOTS', header, [reader])
    return archive_exports(link, native, runtime, cc, header, 'libvive_ffplay_read_pause.a',
                           [match, reader], flags)


if __name__ == '__main__':
    args = arguments(__doc__)
    if '--cc' not in sys.argv and not any(arg.startswith('--cc=') for arg in sys.argv):
        args.cc = os.environ.get('CC', 'clang')
    flags = ['--extra-cflags=-I' + str(args.out.resolve() / 'link')] if args.mode == 'vive' else []
    build(args, [('read-pause', HERE, library)], flags)
