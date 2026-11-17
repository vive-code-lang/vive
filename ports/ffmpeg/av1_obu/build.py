"""Build the checked AV1 readers and packet filters used by FFmpeg."""
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary

filters = ('av1_obu_filter_next', 'av1_obu_filter_plan')
format_roots = ('av1_format_filter', 'av1_format_buffer', 'av1_format_sequence', 'av1_format_record')
format_module = HERE / 'format.vive'
groups = [(format_module, format_roots, (format_module,)),
          (HERE / 'header.vive', ('av1_obu_header', 'av1_obu_header_value', 'av1_sized_obu_header'), ()),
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

LIBRARY = NativeLibrary(HERE, 'av1_obu_vive.h', 'av1_obu_adapter.h',
                        'VIVE_AV1_OBU_LOCAL', 'libvive_av1_obu.a', tuple(groups), host_headers=('av1_obu_format_io.h',), **options)

def library(out, core, native, cc, cflags=(), local_exports=True):
    return LIBRARY.build(out, core, native, cc, local_exports, flags=cflags)

if __name__ == '__main__':
    LIBRARY.main(__doc__)
