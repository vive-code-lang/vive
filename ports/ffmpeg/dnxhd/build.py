"""Build the native VC-3 header package for FFmpeg."""
import argparse
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports


def library(out, core, native, cc, local_exports=True):
    out.mkdir(parents=True, exist_ok=True)
    header = 'dnxhd_vive.h'
    shutil.copyfile(HERE / header, out / header)
    adapter = out / 'dnxhd_adapter.h'
    shutil.copyfile(HERE / adapter.name, adapter)
    roots = ('dnxhd_hr_prefix', 'dnxhd_prefix', 'dnxhd_header_prefix', 'dnxhd_probe')
    groups = [(HERE / 'header.vive', roots, ()),
              (HERE / 'parser.vive', ('dnxhd_frame_end',), ()),
              (HERE / 'encoder.vive', ('dnxhd_encoder_layout', 'dnxhd_write_header'), ()),
              (HERE / 'rows.vive', ('dnxhd_decode_rows', 'dnxhd_row_offset'), ()),
              (HERE / 'quant.vive', ('dnxhd_scale_weights',), ())]
    values = ('dnxhd_header_prefix', 'dnxhd_frame_end', 'dnxhd_encoder_layout',
              'dnxhd_decode_rows', 'dnxhd_row_offset')
    if local_exports:
        embed_exports(adapter, native, core / 'runtime', 'VIVE_DNXHD_LOCAL', header, groups, value_roots=values)
    return archive_exports(out, native, core / 'runtime', cc, header, 'libvive_dnxhd.a', groups, value_roots=values)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--core', type=Path, default=HERE.parents[2] / 'core')
    parser.add_argument('--native', type=Path)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--local-exports', action=argparse.BooleanOptionalAction, default=True)
    args = parser.parse_args()
    print(library(args.output, args.core, args.native or args.core / '.lake/build/bin/nativeC',
                  args.cc, args.local_exports))
