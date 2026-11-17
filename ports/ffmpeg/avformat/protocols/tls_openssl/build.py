"""Build the checked application, TLS/DTLS handshake and OpenSSL BIO procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
IO = ('url_ossl_bio_io', 'url_ossl_bio_ctrl', 'url_ossl_io', 'url_ossl_handshake', 'url_ossl_export', 'url_ossl_event')
SESSION = ('url_ossl_open', 'url_ossl_close')
MATERIAL = ('url_ossl_fingerprint_text', 'url_ossl_private_key', 'url_ossl_certificate', 'url_ossl_make_material', 'url_ossl_read_material')
ROOTS = IO + SESSION + MATERIAL


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    io, session = HERE / 'io.vive', HERE / 'session.vive'
    material = HERE / 'material.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_openssl.h', 'libvive_url_openssl.a',
                           [(io, IO + ('url_ossl_bio_result',), (io,)),
                            (session, SESSION, (session, io)), (material, MATERIAL, (material,))])
