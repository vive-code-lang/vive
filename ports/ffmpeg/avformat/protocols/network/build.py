"""Build local-socket and Gopher URL procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
UNIX = ('url_unix_open', 'url_unix_io', 'url_unix_close')
GOPHER = ('url_gopher_open',)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    unix, gopher = HERE / 'unix.vive', HERE / 'gopher.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_network.h', 'libvive_url_network.a',
                           [(unix, UNIX, (unix,)), (gopher, GOPHER + ('url_gopher_request',), (gopher,))])
