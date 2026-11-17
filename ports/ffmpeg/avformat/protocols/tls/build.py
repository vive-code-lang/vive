"""Build FFmpeg's TLS and DTLS transport procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_tls_underlying', 'url_tls_read_all', 'url_tls_http_proxy')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'transport.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_tls.h', 'libvive_url_tls.a',
                           [(source, ROOTS, (source,))])
