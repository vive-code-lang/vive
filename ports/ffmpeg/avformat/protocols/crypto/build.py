"""Build FFmpeg's registered AES-CBC URL protocol."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    'open': ('url_crypto_open',), 'read': ('url_crypto_read',),
    'write': ('url_crypto_write', 'url_crypto_close'), 'seek': ('url_crypto_seek',),
}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = []
    for name, roots in MODULES.items():
        source = HERE / (name + '.vive')
        groups.append((source, roots + (('url_crypto_restart',) if name == 'seek' else ()), (source,)))
    return archive_exports(out, native, runtime, cc, 'vive_url_crypto.h', 'libvive_url_crypto.a', groups)
