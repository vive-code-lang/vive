"""Build the Mbed TLS session, DTLS-SRTP and certificate procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SESSION = ('url_mbed_handshake','url_mbed_open','url_mbed_io','url_mbed_transport','url_mbed_close','url_mbed_export')
MATERIAL = ('url_mbed_key','url_mbed_certificate','url_mbed_generate','url_mbed_load','url_mbed_copy_pem','url_mbed_fingerprint')
SECRET = ('url_mbed_secret',)
ROOTS = SESSION + MATERIAL


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header,out/header.name)
    session, material = HERE/'session.vive', HERE/'material.vive'
    return archive_exports(out,native,runtime,cc,'vive_url_mbedtls.h','libvive_url_mbedtls.a',
                           [(session, SESSION+SECRET, (session,)),(material, MATERIAL, (material,))])
