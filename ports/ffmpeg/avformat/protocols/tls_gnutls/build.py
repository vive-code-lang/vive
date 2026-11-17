"""Build the GnuTLS session, stream and certificate procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_gnutls_open', 'url_gnutls_handshake', 'url_gnutls_io', 'url_gnutls_callback',
         'url_gnutls_materials', 'tls_fingerprint')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    session, material = HERE/'session.vive', HERE/'material.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_gnutls.h', 'libvive_url_gnutls.a', [
        (session, ROOTS[:4], (session,material)), (material, ROOTS[4:5], (material,)),
        (HERE.parent/'tls/fingerprint.vive', ROOTS[5:], ()),
    ])
