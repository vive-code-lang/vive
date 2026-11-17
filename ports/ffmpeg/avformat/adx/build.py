"""Build the registered FFmpeg CRI ADX and AHX demuxer callbacks."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('cri_probe', 'cri_read_header', 'cri_read_packet')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ('vive_adx_demux.h', 'adx_demux.h'):
        copyfile(HERE/name, out/name)
    source = HERE/'demux.vive'
    return archive_exports(out, native, runtime, cc, 'vive_adx_demux.h', 'libvive_adx_demux.a',
                           [(source, ROOTS, (source,))])
