"""Build the checked VP9 raw-reorder operations for FFmpeg."""
import argparse
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports


def library(out, core, native, cc, local_exports=True):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vp9_reorder_vive.h'
    shutil.copyfile(HERE / header, out / header)
    adapter = out / 'vp9_reorder_adapter.h'
    shutil.copyfile(HERE / adapter.name, adapter)
    groups = [(HERE / 'wire.vive', ('vp9_reorder_input', 'vp9_reorder_header', 'vp9_reorder_show'), ()),
              (HERE / 'order.vive', ('vp9_reorder_before', 'vp9_reorder_decode_first', 'vp9_reorder_emit',
                                    'vp9_reorder_next', 'vp9_reorder_drain'), ())]
    values = ('vp9_reorder_input', 'vp9_reorder_header', 'vp9_reorder_emit', 'vp9_reorder_next')
    if local_exports:
        embed_exports(adapter, native, core / 'runtime', 'VIVE_VP9_REORDER_LOCAL', header,
                      groups, value_roots=values)
    return archive_exports(out, native, core / 'runtime', cc, header, 'libvive_vp9_reorder.a',
                           groups, value_roots=values)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--core', type=Path, default=HERE.parents[3] / 'core')
    parser.add_argument('--native', type=Path)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--local-exports', action=argparse.BooleanOptionalAction, default=True)
    args = parser.parse_args()
    print(library(args.output, args.core, args.native or args.core / '.lake/build/bin/nativeC',
                  args.cc, args.local_exports))
