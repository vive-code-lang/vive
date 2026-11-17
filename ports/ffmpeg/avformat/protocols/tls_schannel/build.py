"""Build the Schannel session, record, and certificate policies."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    'session': ('url_schannel_open','url_schannel_close'),
    'handshake': ('url_schannel_handshake','url_schannel_handshake_loop'),
    'record': ('url_schannel_read','url_schannel_write'),
    'material': ('url_schannel_pem','url_schannel_materials','url_schannel_keys','url_schannel_identity','url_schannel_load','url_schannel_export'),
}
ROOTS = tuple(n for names in MODULES.values() for n in names) + ('tls_fingerprint',)


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for h in HERE.glob('*.h'): copyfile(h,out/h.name)
    trusted = tuple(HERE/(m+'.vive') for m in MODULES)
    groups = [(HERE/(m+'.vive'), names, trusted) for m,names in MODULES.items()]
    groups.append((HERE.parent/'tls/fingerprint.vive', ('tls_fingerprint',), ()))
    return archive_exports(out,native,runtime,cc,'vive_url_schannel.h','libvive_url_schannel.a',groups)
