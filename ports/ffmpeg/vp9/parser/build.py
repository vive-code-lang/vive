"""Build the checked VP9 picture classifier for FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

values = ('vp9_frame_class',)
groups = [(HERE / 'frame.vive', values, ())]

LIBRARY = NativeLibrary(HERE, 'vp9_parser_vive.h', 'vp9_parser_adapter.h',
                        'VIVE_VP9_PARSER_LOCAL', 'libvive_vp9_parser.a', tuple(groups), value_roots=values)

library = LIBRARY.build

if __name__ == '__main__':
    LIBRARY.main(__doc__)
