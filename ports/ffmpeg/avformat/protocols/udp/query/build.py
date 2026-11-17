"""Build the FFmpeg query option grammar and URL percent decoder."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_query_options', 'url_percent_decode')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    copyfile(HERE.parents[3] / 'avutil/overlap_view.h', out / 'vive_query_overlap.h')
    module = HERE / 'query.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_query.h', 'libvive_url_query.a',
                           [(module, ROOTS, (module,))])
