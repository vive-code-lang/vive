"""Build the original FFplay input presentation, initial seek and buffering policy."""
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from play.refresh.build import arguments, build, register_components
from upstream.build import prepare


def library(link, native, runtime, cc, source=None, flags=(), *, local_exports=True):
    source = (source or HERE / 'startup.vive').resolve()
    header, adapter = 'vive_ffplay_read_startup.h', 'ffplay_read_startup_vive.h'
    link.mkdir(parents=True, exist_ok=True)
    for name in (header, adapter):
        shutil.copyfile(HERE / name, link / name)
    policy = (source, ('play_start_match', 'play_start_target', 'play_start_buffer'), ())
    presentation = (source, ('play_read_presentation',), (source,))
    if local_exports:
        embed_exports(link / adapter, native, runtime, 'VIVE_FFPLAY_READ_STARTUP_ROOTS', header, [presentation])
    return archive_exports(link, native, runtime, cc, header, 'libvive_ffplay_read_startup.a',
                           [policy, presentation], flags)


if __name__ == '__main__':
    args = arguments(__doc__)
    if '--cc' not in sys.argv and not any(arg.startswith('--cc=') for arg in sys.argv):
        args.cc = os.environ.get('CC', 'clang')
    flags = []
    if args.mode == 'vive':
        stage = args.out.resolve() / 'src-vive'
        stage.parent.mkdir(parents=True, exist_ok=True)
        if args.source and not stage.exists():
            shutil.copytree(args.source, stage, symlinks=True)
        elif not stage.exists():
            prepare(stage, args.archive)
        register_components(stage, [HERE / 'initial_seek.patch'], None)
        flags.append('--extra-cflags=-I' + str(args.out.resolve() / 'link'))
    build(args, [('read-startup', HERE, library)], flags)
