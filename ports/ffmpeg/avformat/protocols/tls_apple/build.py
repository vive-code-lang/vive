"""Build the Secure Transport lifecycle and stream callbacks."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_apple_tls_open', 'url_apple_tls_callback', 'url_apple_tls_io', 'url_apple_tls_close')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'transport.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_apple_tls.h', 'libvive_url_apple_tls.a',
                           [(source, ROOTS, (source,))])
