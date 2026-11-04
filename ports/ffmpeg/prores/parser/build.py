"""Build the checked ProRes picture parser for FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

values = ('prores_frame_fields',)
groups = [(HERE / 'frame.vive', values, ())]

LIBRARY = NativeLibrary(HERE, 'prores_parser_vive.h', 'prores_parser_adapter.h',
                        'VIVE_PRORES_PARSER_LOCAL', 'libvive_prores_parser.a', tuple(groups), value_roots=values)

library = LIBRARY.build

if __name__ == '__main__':
    LIBRARY.main(__doc__)
