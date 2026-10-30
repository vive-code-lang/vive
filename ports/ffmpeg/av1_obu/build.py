"""Build the checked AV1 readers and packet filters used by FFmpeg."""
import argparse
from pathlib import Path
import shutil
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports

def library(out, core, native, cc, cflags=(), local_exports=True):
    out.mkdir(exist_ok=True, parents=True)
    header = 'av1_obu_vive.h'
    adapter = out / 'av1_obu_adapter.h'
    shutil.copyfile(HERE / header, out / header)
    shutil.copyfile(HERE / adapter.name, adapter)
    filters = ('av1_obu_filter_next', 'av1_obu_filter_plan')
    groups = [(HERE / 'header.vive', ('av1_obu_header', 'av1_obu_header_value', 'av1_sized_obu_header'), ()),
              (HERE / 'bits.vive', ('av1_obu_payload_bits',), ()),
              (HERE / 'filter.vive', filters, ()),
              (HERE / 'sequence.vive', ('av1_config_record', 'av1_config_prefix'), ()),
              (HERE / 'payload.vive', ('av1_sequence_payload',), ()),
              (HERE / 'select.vive', ('av1_sequence_unit',), ()),
              (HERE / 'probe.vive', ('av1_obu_probe', 'av1_annexb_probe'), ()),
              (HERE / 'write.vive', ('av1_config_next', 'av1_config_header'), ())]
    options = dict(procedures={'av1_obu_header_value': 'av1_obu_header'},
                   value_roots=('av1_obu_header_value', 'av1_sized_obu_header', 'av1_obu_payload_bits', *filters, 'av1_config_record', 'av1_sequence_payload',
                                'av1_config_next', 'av1_config_header', 'av1_sequence_unit'))
    if local_exports:
        embed_exports(adapter, native, core / 'runtime', 'VIVE_AV1_OBU_LOCAL', header, groups, **options)
    return archive_exports(out, native, core / 'runtime', cc, header, 'libvive_av1_obu.a',
                           groups, cflags, **options)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--core', type=Path, default=HERE.parents[2] / 'core')
    parser.add_argument('--native', type=Path)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--local-exports', action=argparse.BooleanOptionalAction, default=True)
    args = parser.parse_args()
    native = args.native or args.core / '.lake/build/bin/nativeC'
    print(library(args.output, args.core, native, args.cc, local_exports=args.local_exports))

