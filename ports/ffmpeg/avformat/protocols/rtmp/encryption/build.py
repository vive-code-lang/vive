"""Build RTMP handshake hashing, Diffie-Hellman and the encrypted transport."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
DIGEST = ('rtmp_digest_pos', 'rtmp_digest')
DH = ('rtmp_dh_init', 'rtmp_dh_release', 'rtmp_dh_generate', 'rtmp_dh_public', 'rtmp_dh_shared')
KEYS = ('rtmpe_generate', 'rtmpe_session_keys', 'rtmpe_signature')
TRANSPORT = ('rtmpe_advance', 'url_rtmpe_open', 'url_rtmpe_read', 'url_rtmpe_write', 'url_rtmpe_close')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = []
    for module, roots in [('digest', DIGEST), ('dh', DH), ('keys', KEYS), ('transport', TRANSPORT)]:
        src = HERE / (module + '.vive')
        grants = (src, HERE / 'digest.vive') if module == 'keys' else (src,)
        groups.append((src, roots, grants))
    return archive_exports(out, native, runtime, cc, 'vive_rtmpe.h', 'libvive_rtmpe.a', groups)
