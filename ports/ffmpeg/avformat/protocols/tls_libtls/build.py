"""Build FFmpeg's libtls TLS procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_libtls_open', 'url_libtls_close', 'url_libtls_io', 'url_libtls_callback')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'session.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_libtls.h', 'libvive_url_libtls.a',
                           [(source, ROOTS, (source,))])
