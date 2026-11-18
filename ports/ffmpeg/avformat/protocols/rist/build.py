"""Build FFmpeg's checked librist URL callbacks."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_rist_open', 'url_rist_close', 'url_rist_read', 'url_rist_write')


def library(out, native, cc, runtime):
    src = HERE / 'transport.vive'
    return archive_exports(out, native, runtime, cc, 'vive_rist.h', 'libvive_rist.a',
                           [(src, (*ROOTS, 'rist_error'), (src,))],
                           headers=HERE.glob('*.h'))
