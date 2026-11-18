"""Build FFmpeg's SCTP URL procedures."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_sctp_open', 'url_sctp_read', 'url_sctp_write')


def library(out, native, cc, runtime):
    source = HERE / 'sctp.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_sctp.h', 'libvive_url_sctp.a',
                           [(source, ROOTS + ('url_sctp_scheme',), (source,))],
                           headers=HERE.glob('*.h'))
