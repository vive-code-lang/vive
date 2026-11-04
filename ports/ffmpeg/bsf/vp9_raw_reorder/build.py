"""Build the checked VP9 raw-reorder operations for FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

groups = [(HERE / 'wire.vive', ('vp9_reorder_input', 'vp9_reorder_header', 'vp9_reorder_show'), ()),
          (HERE / 'order.vive', ('vp9_reorder_before', 'vp9_reorder_decode_first', 'vp9_reorder_emit',
                                'vp9_reorder_next', 'vp9_reorder_drain'), ())]
values = ('vp9_reorder_input', 'vp9_reorder_header', 'vp9_reorder_emit', 'vp9_reorder_next')

LIBRARY = NativeLibrary(HERE, 'vp9_reorder_vive.h', 'vp9_reorder_adapter.h',
                        'VIVE_VP9_REORDER_LOCAL', 'libvive_vp9_reorder.a', tuple(groups), value_roots=values)

library = LIBRARY.build

if __name__ == '__main__':
    LIBRARY.main(__doc__)
