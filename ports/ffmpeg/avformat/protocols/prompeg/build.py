"""Build Pro-MPEG row and column parity for FFmpeg."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PACKETS = ('url_prompeg_write', 'prompeg_packet')
TRANSPORT = ('url_prompeg_open', 'url_prompeg_close')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = []
    for module, roots in [('matrix.vive', (*PACKETS, 'prompeg_storage')), ('transport.vive', TRANSPORT)]:
        source = HERE / module
        groups.append((source, roots, (source,)))
    return archive_exports(out, native, runtime, cc, 'vive_prompeg.h', 'libvive_prompeg.a', groups)
