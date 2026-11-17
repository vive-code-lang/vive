"""Build FFmpeg's Icecast source URL procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_icecast_open', 'url_icecast_write', 'url_icecast_close')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'icecast.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_icecast.h', 'libvive_url_icecast.a',
                           [(source, ROOTS + ('url_icecast_content',), (source,))])
