"""Build the native VC-3 header package for FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary

roots = ('dnxhd_hr_prefix', 'dnxhd_prefix', 'dnxhd_header_prefix', 'dnxhd_probe')
groups = [(HERE / 'header.vive', roots, ()),
          (HERE / 'parser.vive', ('dnxhd_frame_end',), ()),
          (HERE / 'encoder.vive', ('dnxhd_encoder_layout', 'dnxhd_write_header'), ()),
          (HERE / 'rows.vive', ('dnxhd_decode_rows', 'dnxhd_row_offset'), ()),
          (HERE / 'quant.vive', ('dnxhd_scale_weights',), ())]
values = ('dnxhd_header_prefix', 'dnxhd_frame_end', 'dnxhd_encoder_layout',
          'dnxhd_decode_rows', 'dnxhd_row_offset')

LIBRARY = NativeLibrary(HERE, 'dnxhd_vive.h', 'dnxhd_adapter.h',
                        'VIVE_DNXHD_LOCAL', 'libvive_dnxhd.a', tuple(groups), value_roots=values)

library = LIBRARY.build

if __name__ == '__main__':
    LIBRARY.main(__doc__)
