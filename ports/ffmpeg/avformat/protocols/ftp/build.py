"""Build the registered FTP session, control, transfer and directory procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    'control': ('url_ftp_line', 'url_ftp_reply', 'url_ftp_passive', 'url_ftp_directory_name'),
    'commands': ('url_ftp_command', 'url_ftp_contains', 'url_ftp_size'),
    'session': ('url_ftp_login',),
    'transfer': ('url_ftp_open', 'url_ftp_seek', 'url_ftp_transfer'),
    'directory': ('url_ftp_read_directory',),
    'actions': ('url_ftp_close', 'url_ftp_open_directory', 'url_ftp_change_path', 'url_ftp_socket'),
}
ROOTS = tuple(name for roots in MODULES.values() for name in roots)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = []
    grants = tuple(HERE / (name + '.vive') for name in MODULES)
    for module, roots in MODULES.items():
        path = HERE / (module + '.vive')
        groups.append((path, roots + (('url_ftp_code',) if module == 'control' else ()), grants))
    return archive_exports(out, native, runtime, cc, 'vive_url_ftp.h', 'libvive_url_ftp.a', groups)
