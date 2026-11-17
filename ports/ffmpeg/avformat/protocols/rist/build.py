"""Build FFmpeg's checked librist URL callbacks."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_rist_open', 'url_rist_close', 'url_rist_read', 'url_rist_write')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    src = HERE / 'transport.vive'
    return archive_exports(out, native, runtime, cc, 'vive_rist.h', 'libvive_rist.a',
                           [(src, (*ROOTS, 'rist_error'), (src,))])
