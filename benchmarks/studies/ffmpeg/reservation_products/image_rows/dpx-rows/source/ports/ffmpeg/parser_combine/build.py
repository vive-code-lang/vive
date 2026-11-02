"""Build the checked frame combiner used by FFmpeg's registered parsers."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports

ROOTS = ('parser_carry', 'parser_overread')
LOCAL_VALUES = ('parser_borrow', 'parser_join_plan')


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'parser_combine_vive.h'
    for name in (header, 'parser_combine_adapter.h'):
        shutil.copyfile(HERE / name, out / name)
    source = HERE / 'combine.vive'
    embed_exports(out / 'parser_combine_adapter.h', compiler, runtime,
                  'VIVE_PARSER_FRAME_LOCAL', header,
                  [(source, (*LOCAL_VALUES, 'parser_append'), ())],
                  value_roots=LOCAL_VALUES, inline_private=(source,))
    return archive_exports(out, compiler, runtime, cc, header, 'libvive_parser_combine.a',
                           [(source, ROOTS, ())], value_roots=ROOTS)
