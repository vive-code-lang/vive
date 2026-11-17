"""Build FFmpeg's registered temporary-file cache protocol."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_cache_open', 'url_cache_read', 'url_cache_seek', 'url_cache_close', 'url_cache_compare')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'cache.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_cache.h', 'libvive_url_cache.a',
                           [(source, ROOTS, (source,))])
