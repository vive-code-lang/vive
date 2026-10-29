"""Build the checked aptX / aptX HD elementary demux callbacks."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
EXPORTS = ('aptx_block_size', 'aptx_read_header', 'aptx_read_packet')
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports


def library(out, native, cc, runtime, sanitize=False, source=None, local_exports=True):
    checked = source or HERE / 'demux.vive'
    acquisition = HERE.parent / 'avformat/packet/read.vive'
    headers = out / 'include'
    headers.mkdir(parents=True, exist_ok=True)
    for name in ('aptx_demux.h', 'aptx_demux_callbacks.h', 'aptx_demux_roots.h'):
        shutil.copyfile(HERE / name, headers / name)
    groups = [(checked, EXPORTS, (checked, acquisition))]
    flags = ('-fsanitize=address,undefined', '-fno-sanitize-recover=all',
             '-fno-omit-frame-pointer') if sanitize else ()
    archive = archive_exports(out, native, runtime, cc, 'include/aptx_demux.h',
                              'libvive_aptx_demux.a', groups, flags)
    if local_exports:
        embed_exports(headers / 'aptx_demux_roots.h', native, runtime,
                      'VIVE_APTX_DEMUX_ROOTS', 'aptx_demux.h', groups)
    return archive
