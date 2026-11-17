"""Build FFmpeg's registered asynchronous prefetch URL protocol."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_async_open', 'url_async_close', 'url_async_read', 'url_async_seek',
         'url_async_worker', 'url_async_pull', 'url_async_interrupted')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'async.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_async.h', 'libvive_url_async.a',
                           [(source, ROOTS + ('url_async_window',), (source,))])
